/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars

/-!
# Statements — Chapter V: The sweep

This file states, as one Lean theorem per clause, the results labelled V.1, … of *Stochastic
Context-Free Grammars and the Harmonic Mean*. Each theorem's docstring opens with its label and the
statement. Each theorem is proved by `exact` with a term that names declarations of the library
`PricedGrammars`, so the theorem is the library's result assembled into the statement. Each
theorem's name says what the theorem proves, in the library's words; where the theorem restates one
theorem of the library it carries that theorem's name, with a word added where the bare name would
mislead or would repeat another statement's name. A statement about a witness grammar has a name
that begins `witness_` and names the grammar. The docstring head carries a key, such as E-V-15, and
a label, V.15, by which these docstrings cite the statement; the printed book numbers its results by
their place in its chapters. A label with a `D`, such as V.D15, names a definition, and one with an
`M`, such as V.M3, a piece of supporting mathematics; the definitions used here are listed under
Modeling decisions. Two paragraphs recur in the docstrings. `Reading:` says how the binders encode
the sentence: which Lean object each symbol is, and how a quantifier or hypothesis is carried.
`Widened:` says where the theorem is more general than its clause in the chapter's usual setting: a
hypothesis it does not use, a wider range, or a fact it adds; the clause in that setting follows. A
name in backticks beside a hypothesis that is not read, such as `hpre`, is only a name for it; the
theorem has no such binder. The clause is the statement a label names; words in quotation marks
after a label, or set beside the clause, are the wording the theorem formalises.

## Main results

* `rampStageLaws_sizeUniform`, `witness_treeSkeleton_forcedLaw_not_sizeUniform` (V.D11): at a base
  law uniform within every size every stage law of the ramp is uniform within every size; a forced
  law of Laps need not be.
* the clauses E-V-25(a)–(d) (V.25): rows that agree with a base within every size from the start
  agree with it within every size from every reachable rule; hence, with a cyclic component
  reachable from `s`, the ramp at any positive strength is the pricing of no share vector on `G`
  at any charge.
* the clauses E-V-27(a)–(e) (V.27): at every strength the ramp exists, is unique and is identified
  by its stationarity condition, for every base law and every repeat measure; the least strength
  that meets the budget gives the closest law that meets it.
* the clauses E-V-28(a)–(d) (V.28): with a cyclic component reachable from `s`, the budget is
  strictly attainable at every stage of the sweep.
* `witness_skewBase_reading_lt_leastReadingProjection`,
  `witness_evenBase_exists_lagrangian_lt_of_history` (V.28(c), V.35): on one rule with two terminal
  productions, the fallback is least over the family only, and the flat-base reading of the ramp
  needs its hypothesis on the history.
* the clauses E-V-29(a)–(c) (V.29): a finite frontier costs a certified truncation gap.
* the clauses E-V-30(a)–(d) (V.30): the counter skeleton is admissible, forgetting the counter is a
  bijection on derivations, and every member of the truncated family is the pricing of the counter
  skeleton at exactly one share vector at every positive charge.
* the clauses E-V-17(a)–(c) (V.17): on a base with a cyclic component reachable from `s`, at any
  repeat measure, every stage keeps the base's exponent, yet the run finds a `1 − δ` fraction new at
  every checkpoint and `ln U(N)/ln N → 1` almost surely.
* `rowStageExponent_transfer`, `rpow_flooredCertExponent_le_countingFunction_strata`,
  `lawStageExponent_transfer_of_counterLaw` (V.18–V.20): the run transfer holds for any sequence of
  laws fixed before the draws; the stage certificate bounds a law's counting function from below and
  applies to every ramp stage.
* `stageLaws_budget_nested`, `monotone_sweepLeastBudgetEntropy`,
  `discreteRelEntropy_stageLaws_le_succ`, `sweepStrength_ne_top` (V.20(c), the budget and the
  entropy along the stages): on every productive grammar, at every repeat measure, the budget sets
  of the earlier stages contain those of the later from a stage of positive strength, the least
  relative entropy that meets the budget is nondecreasing, and so is that of the stage laws under
  the stated condition on their strengths and frontiers; a reachable cyclic component keeps every
  strength finite.
* `witness_twoSizesGrammar_relEntropy_infinite_strength`,
  `witness_chainTruncationGrammar_budget_not_nested`, `witness_threeSizesGrammar_relEntropy_falls`
  (V.20(c), witnesses): the finite strength of the later stage and the positive strength are needed,
  and the relative entropy can fall where the frontier rises.
* `ae_tendsto_log_nodeCount` (V.24): when `U(N) = N^{1−o(1)}` almost surely and the stage laws have
  expected size at most `N^{o(1)}`, the nodes per distinct derivation are `N^{o(1)}` almost surely.
* `size_sweep_cost_of_spread`, `size_sweep_cost_of_heavySpread`, `size_sweep_size_floor_of_card_le`,
  `size_sweep_heavy_size_linear`, `size_sweep_heavy_size_floor_collision` (V.24): the cost read
  from the base — logarithmic where some lengths of logarithmic size are spread, or spread outside
  a heavy set of small enough share; a power of the count where the derivations are few; linear at
  every budget below a heavy mass at every length, and at every budget at the collision measure.
* `size_sweep_size_linear_of_exactCount_le`, `size_sweep_size_upper_of_window` (V.24): linear where
  the derivations of each length are boundedly many; at most a constant times the length a spread
  window of lengths needs.
* `witness_tiedBranchGrammar_floor_log`, `witness_threeSizesGrammar_factor_falls` (V.24(l),
  witnesses on the floor): a small floor does not rule out a stall, and at the flat base a stage's
  factor can fall in the size.
* `size_sweep_size_spreadSize`, `size_sweep_size_spreadSize_budget`,
  `size_sweep_cost_of_heavyShare`, `size_sweep_spreadSize_le_log`,
  `witness_spreadSizeJump_sweep_cost`, `witness_tiedBranchGrammar_two_orders` (V.24(m)(v), the cost
  at every base): where a cyclic component is reachable, the expected size of the stage laws is
  bounded below by the spread size `sps` of the base and above by a constant times one plus `sps`,
  read at another share and another count. It is logarithmic at a budget below one that is at least
  the gradient bound times a share of heavy derivations at which the spread size is logarithmic;
  where it is logarithmic, so is the spread size at every share above the budget. Two witnesses show
  a jump at a budget and that the gradient bound does not decide the order.
* `size_sweep_size_collisionSize` (V.24(m)(vi), the collision measure): at the collision measure the
  stage laws' expected size is bounded below and above by the least expected size of a law of small
  collision probability.
* `witness_tiedBranchGrammar_tie_sweep_exact_log`, `witness_tiedBranchGrammar_tie_nodes` (V.36, the
  tie): on V.22's grammar at `a = b`, at the exact measure and every budget from `π_A` on, the
  expected sizes are `O(ln N)`, and on `[π_A, 1)` the expected number of nodes through draw `n` is
  of order `n ln n`.
* `repeatMeasure_sandwich`, `rampFlatBase_objective_eq`, `distinctCountUpto_comp_le`,
  `repeatFraction_le_one_sub_integral_distinctCountUpto_comp`,
  `integral_sub_distinctCountUpto_comp_le`, `distinctCountUpto_ceiling_of_boundedFibers`,
  `one_sub_integral_distinctCountUpto_comp_le_of_runReading_le`,
  `witness_imageRepeats_const_comp_distinctCountUpto`, `witness_diracLaw_repeatFraction_eq_zero`,
  `witness_diracLaw_not_boundedFibers_const`, `witness_diracLaw_not_ceiling_const`,
  `witness_diracLaw_ceiling_attained` (V.31, V.35): every repeat measure lies between the exact
  repeat fraction and the collision measure; at the flat base the ramp is the law of greatest
  entropy under a multiplier per node and per expected repeat.
* `chart_installedShares_eq_maskedRows_unique`, the clauses E-V-38(M1)–(M6) (V.37, V.38): the
  pricing output of the decorated skeleton at the door share vector is the weight table Laps draws
  from; the head-exact measure dominates the exact repeat fraction.
* `forcedLaw_singleton_le_spine`, `exists_setting_headExactReading_le`,
  `search_met_headExactReading_le` (V.39–V.41): forced stays make heavy derivations light, the
  budget is attainable by some setting, and a reported `met = true` is certified.
* `diversity_acyclicBelow_leastCollision`, `ae_tendsto_log_distinctCountUpto_of_budget`,
  `forcedStageLaws_congr_clock` (V.42–V.44): with no cyclic component reachable the Diversity law
  repeats least among i.i.d. stage laws; with one reachable, Laps finds a `1 − δ` fraction new at
  every checkpoint it meets and, when every stage meets the budget, `ln U(N)/ln N → 1` almost
  surely; the sweep is stateless, a pause and a resume being the same sweep.
* `exists_lt_one_forall_forcedLaw_singleton_le`, `roundFactor_lt_one_iff_not_isNoChoice`,
  `forcedLaw_singleton_le_rounds`, `forcedLaw_singleton_le_perForcedStay`,
  `witness_forcedBelow_exists_lt_forcedLaw` (V.39(a), every setting): the forced mass of every
  derivation that enters a cyclic component `C` has two bounds, a constant below one, the same for
  every setting, times a power of the forced-stay factor of `C`, and the same constant times a power
  of its round factor, both factors read at that constant; each falls geometrically in the minimum
  where its factor is below one, and at a strictly positive law of a productive grammar the round
  factor is below one exactly when `C` has choice; where no other cyclic component reachable is
  forced the bounds read the rates of `C`, and a witness shows that condition is needed.
* `exists_pos_forall_exists_le_forcedLaw_iff`, `exists_pos_forall_exists_le_forcedLaw_iff_isRigid`,
  `exists_pos_forall_exists_enters_le_forcedLaw`,
  `exists_lt_one_forall_forcedLaw_le_pow_of_isNoChoice`, `witness_noChoiceFallGrammar_forcedLaw_le`,
  `witness_selfLoopTailGrammar_forcedLaw_heaviest`, `witness_coarsestMergeStartGrammar_spreading`
  (V.39(b), a no-choice component): on a no-choice component the heaviest mass keeps a floor exactly
  under the stated condition on the rules outside it, the rigid components at a strictly positive
  law, and falls geometrically otherwise, with witnesses.
* `witness_exponentFallGrammar_lawCriticalOrder_lt` (V.43, forcing and the exponent): on a witness a
  forced stage law has a strictly smaller exponent than the base.
* `one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq`, `log_sum_inequality`,
  `hasSum_logSumTerm_discreteRelEntropy`, `abs_sub_le_sqrt_of_discreteRelEntropy_le` (V.M1–V.M3):
  the supporting mathematics — the second Bonferroni inequality at equal numbers, the log-sum
  inequality, and Pinsker's inequality with the relative entropy of two laws read as `Σ P ln(P/P′)`.
* `klReal_gibbs` (V.M4): the Gibbs variational inequality, in one term.

## Modeling decisions

The docstrings use the conventions below; a `Reading:` paragraph repeats one where the statement
turns on it.

* **Words.** A *run* is a sequence of independent draws of derivations, made in stages; a stage ends
  at a *checkpoint* `N_{j+1}`, and all its draws come from one *stage law* `μ_j`. A clock *with
  slack* `Δ` (`σ` in the theorems) has `e N_j ≤ N_{j+1} ≤ e N_j + Δ`. `U(N)` is the number of
  distinct derivations among the first `N` draws. A *repeat measure* `ℛ` is a reading of how much a
  run repeats; the *budget* `δ` is the largest reading a stage may have, and a stage law *meets the
  budget* when its reading is at most `δ`. The *ramp* is the family of laws that fade derivations
  which have become *stale* (likely to have been drawn already), by a factor that depends on the
  size alone; its *strength* is `λ`, and its *frontier* `𝒥` is the size from which on all sizes
  carry one factor. The *sweep* runs the ramp stage by stage at the least strength that meets the
  budget, with the truncation tolerance `ε_tr` (`η` in the theorems). *Laps* is the other sweep: it
  forces a derivation to stay in a cyclic component for a drawn number of *forced stays* before it
  may leave. An *exit rule* of a cyclic component is a rule of it that has an exit. A law is *safe*
  when it is proper, strictly positive and subcritical. A law is *installed* when a grammar is given
  the share vector that prices to it. CONSTRAIN, in Chapter VII, is the change of a grammar that
  keeps the derivations a tree automaton accepts.
* **Conditions (M1)–(M6) of a repeat measure.** (M1) it is at least the expected number of repeats;
  (M2) a stage of `m` draws from `Q` adds `m` times a sum over derivations, each term the integral
  of a gradient from `0` to the mass `Q` gives the derivation; (M3) the gradient is continuous,
  nondecreasing, between `0` and a bound `Λ`, and positive at positive mass when the stage has two
  draws or more; (M4) at mass `0` it is at most the number of times the history is expected to have
  drawn the derivation; (M5) its slope is at most `m − 1`; (M6) the empty run reads `0`, the stages
  add up to the run, and the part a stage adds does not fall when the history grows or the stage
  lengthens.
* **Definitions by label.** I.D8: the pricing output and priced grammars; I.D18: sizes, the singular
  point and the flat laws; II.D7: powered sums and collisions; II.D8: strata, pressure and the
  discovery exponent; II.D9: rigid components; II.D11: the certificate and its widening grid;
  II.D12: component pressure and returns; II.D13: cut pricings and cut laws; II.D14: the relative
  entropy of two laws; II.D22: the cross collision mass; II.D24: enumeration; IV.D5: the Diversity
  base; V.D9: the clock; V.D11: the base; V.D13: draws, the run and the repeat measure; V.D14:
  staleness and the ramp; V.D15: the budget, the strength and the stage law; V.D16: the counter
  skeleton and the frontier; V.D17: the stage law on the counter skeleton; V.D19: the order-one gap
  and the heavy mass; V.D20: forced stays, the forced law and the decorated skeleton; V.D21: the
  stage law of Laps; V.D22: the pair skeleton and the head-exact measure; V.D24: the search of a
  stage; V.D25: a grammar without a reachable cyclic component; V.D26: statelessness.

* **Admissible grammar.** `{V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)` with a
  start `s : V`: preconditioned at `s` and productive (`G.IsAdmissibleGrammar s γ` where
  a charge is in play; `IsAdmissibleSkeleton G s`, local to this file, where none is). A set `C` of
  rules is reachable from `s` when one of its rules is in `Condensation.downClosure G s`
  (`ReachesSet`). Cyclic components are the members of `Condensation.cycComponents G`.
* **The base.** Rows `P : G.ProdFun` that are proper, strictly positive and subcritical: exactly
  the laws of full and cut bases (I.21, I.22); the base law is `G.derivationMeasure P hP s`.
* **The family, the ramp, the run.** Law-generic objects on `T = G.Derivation s` with the size
  map `DerivationLaw.nodeCount`: the size-invariant family and its truncations
  (`ClassInvariantLaw`, classes `truncatedSize nodeCount J`, `J : ℕ∞`); draw counts, expected
  repeats and the cross collision mass (`StageDrawRepeats`); the run is
  `StageClock.sweepMeasure N law` on a slack clock, stage `0` absorbing the draws below `N 0`.
* **The repeat measure (V.D13(b)).** Every statement of the ramp and the sweep holds at every
  repeat measure, a binder `R : RepeatMeasure (G.Derivation s)` (`RepeatMeasure`: the gradient
  `ℛ′_τ`, the run total, the gradient bound `Λ` and the conditions (M1)–(M6) as fields); against a
  history `hist` and a stage of `nj` draws, `ℛ(N; Q)` is `R.reading hist Q nj`, `ℛ_d(N; Q)` is
  `R.perDraw hist Q nj`, `h = N_j ℛ(N_j)` is `R.total hist`, `ℛ(N_{i+1})` of a run is
  `R.runReading`, `Λ` is `R.bound`. A statement naming one measure says so: the exact measure is
  `Ramp.exactMeasure` (`exactR G s`), whose reading is the expected repeat fraction
  `repeatFraction` (`ExactRepeatMeasure`).
* **The ramp and the sweep over a repeat measure.** The staleness, the Lagrangian, the minimiser,
  the stationarity form and the least-reading fallback (`RampRepeatPenalty`); the budget, the
  truncated ramp and the least strength (`RampBudgetStages`, cap-free); the sweep of these
  statements is the one at the length-bound cap `κ^cap_𝒥(λ) = min(e^{λΛ}, κ_𝒥(λ), κ°_𝒥(λ))` (V.D16),
  the ratio cap `CappedRamp.RatioCap.size` (`SizeCapCertificate`): its sharp frontier certificate,
  truncation gap, qualifying levels, frontier and stage laws are `CappedRamp.sharpTailBound`,
  `stageGap`, `IsQualifyingLevel`, `truncationLevel` and
  `CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` (`SizeCapStages`). The ramp is stated
  once, over a repeat measure; the exact repeat measure (`Ramp.exactMeasure`, its reading the repeat
  fraction by `Ramp.perDraw_exactMeasure`) is one instance, and no statement reads a
  coincidence-probability object.
* **The counter skeleton.** `Skeleton.nodeCounter`, `Skeleton.counterSkeleton`,
  `counterLaw`, `counterShares` and the masked variants. The counter skeleton is the labelled copy
  the labelled-copy door reads, not an object the program builds: the stage law is drawn from its
  conditional rows, and `counterShares` is their door share vector (V.30(c)), a theorem's object,
  never formed.
* **The size tilt and the Boltzmann base.** `SizeTilt` (I.D18).
* **Enumeration** is not stated in this file: `SizeEnumeration` (canonical list, rank/unrank,
  global index, probability rank) is read by the Chapter II statements II.48, II.49.
* **Measurements (Chapter II).** `β* = G.discoveryExponent Q s`, `ν = G.countingFunction Q s`,
  `r = G.sizeDecayRate Q s`, strata `G.strataSum Q s n β`, the certificate
  `WideningGrid.flooredCertExponent`; `U(N) = ProbabilityTheory.Occupancy.distinctCountUpto N ω`.
* **Junk values.** Where a built object has a junk value, the statement adds the non-junk conjunct
  or states the hypothesis that excludes it.
* **Pricing coordinates.** No statement edits a probability: a law named by a property (a size
  tilt, a member of the family) is installed only as its chart-inverse share vector; a stage law is
  drawn from the counter skeleton's conditional rows, its door share vector (V.30(c)) a theorem,
  never formed.

* **The witnesses at every ratio cap (V.20(c), and the falling factor of V.24(l)).** Their stage
  laws are `CappedRamp.stageLaws` at an arbitrary ratio cap; the chapter's sweep is the case of the
  cap by size.

### Laps (V.37–V.44, V.46–V.49)

* **Grammar and base.** The Laps objects live in `Type`, so these statements take `{V : Type}`;
  the admissible grammar, the start and the base `P` are as above.
* **Settings and the forced law (V.D20).** A setting is `σ : Laps.DecoratedSkeleton G` (a minimum
  and a positive width per cyclic component, a switch); `baseSetting G` is `L ≡ 0`, `W ≡ 1`,
  switch off. The labelled rows are `σ.rows P` on the duplication `σ.replicate` (zero off the
  allowed productions) and `σ.maskedRows P` on the decorated skeleton `σ.skeleton`; they are the
  weight table Laps draws from, and their door share vector at the lifted charge is the chart's
  read-off `σ.installedShares γ P` (V.37(a)), a theorem's object, never formed: the decorated
  skeleton is the labelled copy the labelled-copy door reads, not an object the program builds.
  The forced law is `σ.forcedLaw P hPp s`, the image under forgetting the labels, a sum over
  decorations. Nodes of a labelled derivation are `DerivationNodes.Node`; forced stays are counted
  by `forcedStaysAbove`, stays applied at the exit rules of a component by `exitRulePassCount`, exit
  rules by `exitRuleCount`.
* **The head-exact measure (V.D22).** Generic over a countable outcome type with measurable
  singletons: the heavy head `Ramp.heavyHeadFinset`, the cumulative head `Ramp.cumulativeHead`,
  the read head `Ramp.stageReadHead`, the total `Ramp.headExactTotal` (`N·ℛ`) and the reading
  `Ramp.headExactReading`. It is not a `RepeatMeasure` (its run consistency is an inequality):
  (M1)–(M6) are standalone statements about its per-derivation gradient `headExactGradient` (the
  exact measure's on the head, the collision measure's off it).
* **The search and the stages (V.D21, V.D24, V.D26).** `StageSearch.SearchInput.search` over the
  settings of `G` and the recursion `StageSearch.stageLaws`. The lap sweep's own stage data are
  `Laps.stageSearchInput` (V.D24's candidate steps, `Laps.DecoratedSkeleton.candidateSteps`, with
  the head-exact reading) and its stage laws `Laps.forcedStageLaws`; `forcedStageLaws_congr_clock`
  and `forcedStageLaws_eq_derivationMeasure_of_isAcyclicBelow` are stated on them. Other clauses are
  stated more widely: those of V.41 for every search whose certifying reading bounds the head-exact
  reading, `ae_tendsto_log_distinctCountUpto_of_budget` for every sequence of stage laws. The
  expected nodes per draw is `Skeleton.expectedNodeCount`.

## Scope

This file proves nothing new: every theorem is `exact` of a term over the library. The claim of each
theorem is its type; a `Reading:` paragraph explains how the type encodes the sentence and adds
nothing to it. Besides the theorems, the file defines the witness grammars it names and
abbreviations of library objects (`IsAdmissibleSkeleton`, `ReachesSet`, `sweepReading`,
`forcedStaysAbove`, …); the facts about the witnesses are proved in the library, much of it under
`PricedGrammars/Witness/`. No open question is stated as a theorem. Two are named beside the
theorems they would extend, and nothing is claimed for them: whether the strength of the ramp is
nondecreasing from some stage on (V.20(c), where it is shown that it can fall), and whether the
survival ratio of a stage law against the flat base is nondecreasing with a cyclic component
reachable (`stageLaws_lawMeanSize_ge_of_monotone`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal BigOperators

namespace PricedGrammars.Book.ChapterV

open PricedGrammars Skeleton

/-! ### Abbreviations of library objects, local to this file -/

section LocalDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The skeleton is admissible from a start** (an abbreviation local to this file): some charge
makes `Skeleton.IsAdmissibleGrammar` hold — equivalently `G` is preconditioned at `s` and
productive. Used where a statement carries no charge of its own. -/
abbrev IsAdmissibleSkeleton (G : Skeleton V) (s : V) : Prop := Skeleton.IsAdmissibleSkeleton G s

/-- **A set of rules reachable from a start** (an abbreviation local to this file): some rule of `C`
lies in the (reflexive) down-closure `Condensation.downClosure G s`. -/
abbrev ReachesSet (G : Skeleton V) (s : V) (C : Finset V) : Prop := Skeleton.ReachesSet G s C

/-- **The expected size under a law on derivations** (a definition local to this file). -/
noncomputable def lawMeanSize (G : Skeleton V) (s : V)
    (q : Measure (G.Derivation s)) : ℝ≥0∞ :=
  ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂q

/-- **The nodes generated by the first `N` draws** of a run (local to this file): the total
number of applying nodes of the first `N` derivations drawn. -/
noncomputable def nodesUpto (G : Skeleton V) (s : V) (N : ℕ)
    (ω : ℕ → G.Derivation s) : ℝ :=
  ∑ i ∈ Finset.range N, (DerivationLaw.nodeCount (ω i) : ℝ)

/-- **The stage exponent of a sequence of rows** (a definition local to this file): `ζ_j = ln
ν_j(n̲_j) / ln n̲_j` with `ν_j` the counting function of the rows `Q j` from `s`. -/
noncomputable def rowStageExponent (G : Skeleton V) (s : V) (N : ℕ → ℕ)
    (Q : ℕ → G.ProdFun) (j : ℕ) : ℝ :=
  StageClock.exponentAt (G.countingFunction (Q j) s) (StageClock.certifiedLength N j)

end LocalDefinitions

/-! ### Discovery, certificates and the run -/

/-- **E-V-15** (V.15, the exponent from a stay bound). For a priced grammar with `C ∈ cyc(G)`
reachable from the start whose stays all have output at most `P_st < 1`,
`β* ≥ 1 − ln(1/ρ_C)/ln(1/P_st)`.

Reading: the rows are those of a priced grammar of `G` or the drawn rows of a cut pricing
(`IsDrawnRows`), which are always strictly positive and subcritical; "whose stays all have output at
most `P_st`" is the bound on every stay (in `G`) of every rule of `C`; `ρ_C` is the component radius
of the mean matrix of the rows on `G`; `β*` is read from `s` on those rows. -/
theorem le_discoveryExponent_of_stay_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (Q : G.ProdFun) (hQ : IsDrawnRows G Q) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) (hreach : ReachesSet G s C) (q : ℝ) (hq : q < 1)
    (hstay : ∀ R ∈ C, ∀ p ∈ Condensation.stayFace G R, Q R p ≤ q) :
    1 - Real.log (1 / Matrix.componentRadius (G.meanMatrix Q) C) / Real.log (1 / q) ≤
      G.discoveryExponent Q s := by
  exact Skeleton.le_discoveryExponent_of_stay_bound hQ hC hreach hq hstay

/-- **E-V-18(a)–(d)** (V.18). Let draws be independent, stage `j` (checkpoints with slack, V.D9(a))
drawing from a law `μ_j`, the sequence `(μ_j)` deterministic and fixed before any draw, every `μ_j`
the derivation law of proper subcritical rows on one skeleton (every cut law included). With
`ζ_j := ln ν_{μ_j}(n̲_j)/ln n̲_j`: (a) `ζ_j ≤ 1`; (b) if `liminf_j ζ_j > 0` then almost surely
`liminf_N ln U(N)/ln N ≥ liminf_j ζ_j`; (c) if `ζ_j → 1` then `ln U(N)/ln N → 1` almost surely;
(d) no stage is compared with another, no common base is used, and the sequence may be chosen by
any deterministic rule, including one that reads `cert` of candidate grammars. (e) is
`lawStageExponent_transfer_countable`.

Reading: `μ_j` is the derivation measure from `s` of rows `Q j` (proper and subcritical on `G`:
every cut law is such; the stage laws of the ramp in general are not, V.25(c), and E-V-18(e) covers
them); `law j` is `μ_j` as a probability measure (the first conjunct makes the hypothesis `hlaw`
satisfiable); the draws are `StageClock.sweepMeasure`, which also draws the indices below `N_0` from
`μ_0`; `ν_{μ_j}` is the counting function of the rows; the `liminf`s are real (`ζ_j ∈ [0,1]`,
`ln U(N)/ln N ∈ [0,1]`); (d) is the universality over deterministic sequences `Q` (nothing in the
statement reads another stage or a base).

Widened: the positivity hypothesis `hQpos` is not read. -/
theorem rowStageExponent_transfer {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) (Q : ℕ → G.ProdFun)
    (hQp : ∀ j, G.IsProperLaw (Q j))
    (hQsub : ∀ j, G.IsSubcriticalLaw (Q j)) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (hlaw : ∀ j, (law j : Measure (G.Derivation s)) = G.derivationMeasure (Q j) (hQp j) s) :
    (∀ j, IsProbabilityMeasure (G.derivationMeasure (Q j) (hQp j) s)) ∧
    (∀ j, rowStageExponent G s N Q j ≤ 1) ∧
    (0 < liminf (rowStageExponent G s N Q) atTop →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        liminf (rowStageExponent G s N Q) atTop ≤
          liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) /
            Real.log n) atTop) ∧
    (Tendsto (rowStageExponent G s N Q) atTop (𝓝 1) →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω)
            / Real.log n)
          atTop (𝓝 1)) := by
  exact Skeleton.rowStageExponent_transfer G s hN Q hQp hQsub law hlaw

/-- **E-V-18(e)** (V.18(e)). The proof reads each `μ_j` only as a law on a countable
set: (a)–(d) hold for every sequence of laws on one countable namespace, with `U(N)` and `ν_j`
read on those laws — in particular on the images of the `μ_j` under a fixed map into the
namespace (e.g. the unfold of a lifted skeleton into base derivations, when a run counts base
derivations).

Reading: the namespace is a countable type `T` with measurable singletons; the laws are any
sequence `lawT` of probability measures on `T` (the image laws `μ_j.map f` of a measurable `f`
are one instance); `ν_j` is the counting function of the point masses of `lawT j`
(`StageClock.lawStageExponent`); `U(N)` counts distinct outcomes among independent draws of
`lawT`; other conventions as `rowStageExponent_transfer`.

Widened: the positivity hypothesis `hQpos`, the measurability `hf` and the
image-law identification `hlawT` (and with them the map `f`) are not read. -/
theorem lawStageExponent_transfer_countable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) (Q : ℕ → G.ProdFun)
    (hQp : ∀ j, G.IsProperLaw (Q j))
    (hQsub : ∀ j, G.IsSubcriticalLaw (Q j)) (T : Type*) [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T]
    (lawT : ℕ → ProbabilityMeasure T) :
    (∀ j, IsProbabilityMeasure (G.derivationMeasure (Q j) (hQp j) s)) ∧
    (∀ j, StageClock.lawStageExponent N lawT j ≤ 1) ∧
    (0 < liminf (StageClock.lawStageExponent N lawT) atTop →
      ∀ᵐ ω ∂StageClock.sweepMeasure N lawT,
        liminf (StageClock.lawStageExponent N lawT) atTop ≤
          liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) /
            Real.log n) atTop) ∧
    (Tendsto (StageClock.lawStageExponent N lawT) atTop (𝓝 1) →
      ∀ᵐ ω ∂StageClock.sweepMeasure N lawT,
        Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω)
            / Real.log n)
          atTop (𝓝 1)) := by
  exact ⟨fun j => Skeleton.isProbabilityMeasure_derivationMeasure (hQp j) (hQsub j) s,
    StageClock.lawStageExponent_transfer hN lawT⟩

/-- **E-V-19(a)** (V.19(a)). For every
priced grammar `Q` (every cut law of a cut pricing included),
start `s` and horizon `x > 1`, on Chapter II's widening grid (II.D11) with strata from the recursion
II.24: for every tuple with `ε_+ + ε_− < 1`,
`ν_Q(e^{(a+δ)n}) ≥ (1 − ε_+ − ε_−) S_n(β) e^{β(a−δ)n}`; hence `ν_Q(x) ≥ x^{cert_Q(x)}` whenever a
tuple qualifies at `x`, and `cert_Q(x) ≤ 1`.

That `cert_Q(x)` is a finite computation from the rows or their certified bounds, safe
under rounding, is V.19(a′) (`flooredCertExponent_congr_of_read`, …
`le_flooredCertExponent_of_bracket`); its operation count is V.19(a′)′
(`strataConv_eq_strataSum_and_strataConvOps_le`). "A function of `Q`, `x` and the grid only" holds
by construction: `flooredCertExponent g (strataSum Q s) x` reads nothing else. The
strata are the stratum sums; that II.24's recursion computes them is II.24's.
Reading: `Q` is the output of a priced grammar or the drawn rows of a cut pricing
(`IsDrawnRows`); a tuple is II.D11's
(`n ≥ 1`, `β ∈ (0,1]`, `0 < u < β`, `u′ > 0`, `a ∈ ℝ`, `δ > 0`) with `ε_±` the built
`epsPlus`/`epsMinus` of the strata; `S_n(β)` is read through `toReal` (finite at a strictly
positive law); `cert_Q(x) ≤ 1` is stated at every horizon `x > 1`.

Widened: the positivity hypothesis `hQpos` and the subcriticality hypothesis
`hQsub` are not read.

Widened: the first clause is stated at every tuple with `β ≥ 0` and `u, u′ > 0`, which II.D11's
tuples have, and without `ε_+ + ε_− < 1`; where the two errors add up to one or more it says
nothing. -/
theorem rpow_flooredCertExponent_le_countingFunction_strata {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (g : WideningGrid) :
    (∀ p : WideningGrid.Tuple, 0 ≤ p.β → 0 < p.u → 0 < p.u' →
      (1 - WideningGrid.epsPlus (G.strataSum Q s) p - WideningGrid.epsMinus (G.strataSum Q s) p) *
          (G.strataSum Q s p.n p.β).toReal * Real.exp (p.β * (p.a - p.δ) * p.n) ≤
        (G.countingFunction Q s (Real.exp ((p.a + p.δ) * p.n)) : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x) ∧
    (∀ x : ℝ, 1 < x →
      (∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p) →
      x ^ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ≤
        (G.countingFunction Q s x : ℝ)) ∧
    ∀ x : ℝ, 1 < x → WideningGrid.flooredCertExponent g (G.strataSum Q s) x ≤ 1 := by
  exact (fun hc hf => ⟨hc.1, hf.1, hf.2.2, hf.2.1⟩)
    (WideningCertificate.certificate_bounds hQ s g)
    (CertificateFloor.flooredCertificate_bounds hQ s g)

/-- **E-V-19(b)** (V.19(b), the certificate tends to the exponent). For every priced grammar `Q`
(every cut law of a cut pricing included) on a productive skeleton and every start `s`, on Chapter
II's widening grid, `cert_Q(x) → β*(Q)` as `x → ∞`.

No regularity of the census is assumed: it holds at every priced grammar whose census grows and from
whose start a cyclic component is reachable (II.22(b)), and where the census does not grow the
exponent is zero.

Reading: `cert_Q` is the floored certificate of II.D11, `β*(Q)` is `G.discoveryExponent Q s`, and
the limit is one of real numbers. The lower half, that `cert_Q(x)` in the end exceeds every order
below `β*`, is II.24's; the upper half is `rpow_flooredCertExponent_le_countingFunction_strata` with
the limit `ln ν_Q(x)/ln x → β*` of II.19.

Widened: the skeleton need not be preconditioned at `s`, and that the rows are strictly positive and
subcritical is not a hypothesis, since the rows of every pricing are. -/
theorem tendsto_flooredCertExponent_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (hG : G.Productive) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (g : WideningGrid) :
    Tendsto (fun x : ℝ => WideningGrid.flooredCertExponent g (G.strataSum Q s) x) atTop
      (𝓝 (G.discoveryExponent Q s)) := by
  exact Skeleton.tendsto_flooredCertExponent_of_isDrawnRows hG hQ s g

/-- **E-V-19(a′)(i), what the certificate reads** (V.19(a′)(i)). At a horizon `x`, write `n_cert(x)
:= ⌊ln x / a_min(x)⌋`, with `a_min(x)`, `a_max(x)`
and `K(x)` of II.D11: the certificate reads the stratum sums `S_n(β)` only at sizes
`1 ≤ n ≤ n_cert(x)` and orders `β ∈ {j/K(x) : 1 ≤ j ≤ K(x)(K(x)+1)}` — two strata families agreeing
there give the same certificate.

Reading: the strata families are arbitrary `S, S' : ℕ → ℝ → [0, ∞]` (the certificate is a function
of the strata and the grid only); the certificate is `WideningGrid.flooredCertExponent`.

Widened: stated at every horizon `x`, not only `x > 1` (at `x ≤ 1` the grid is empty and both
certificates read `0`). -/
theorem flooredCertExponent_congr_of_read (g : WideningGrid) (S S' : ℕ → ℝ → ℝ≥0∞) (x : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊Real.log x / g.aMin x⌋₊ → ∀ j : ℕ, 1 ≤ j →
      j ≤ g.K x * (g.K x + 1) → S n ((j : ℝ) / g.K x) = S' n ((j : ℝ) / g.K x)) :
    WideningGrid.flooredCertExponent g S x = WideningGrid.flooredCertExponent g S' x := by
  exact WideningGrid.flooredCertExponent_congr_of_read g S S' x h

/-- **E-V-19(a′)(i), the tuple count and the maximum** (V.19(a′)(i)). At a horizon `x`, with
`n_cert(x) := ⌊ln x / a_min(x)⌋` and `K(x)` of II.D11, the grid has at most
`n_cert(x)·K(x)⁶·(⌊K(x)(a_max(x) − a_min(x))⌋ + 1)` tuples, and for every strata family the
certificate is the largest value of the qualifying grid tuples, floored at `0`: no qualifying tuple
has a larger value, and the certificate is `0` or the value of a qualifying grid tuple.

Reading: the grid is `WideningGrid.gridTuples g x`; the strata are an arbitrary family
`S : ℕ → ℝ → [0, ∞]`; "value" and "qualifying" are `WideningGrid.value` and
`WideningGrid.Qualifies`.

Widened: stated at every horizon `x` (at `x ≤ 1` the grid is empty). -/
theorem card_gridTuples_le_and_flooredCertExponent_max (g : WideningGrid) (x : ℝ) :
    (g.gridTuples x).card ≤
        ⌊Real.log x / g.aMin x⌋₊ * g.K x ^ 6 * (⌊(g.aMax x - g.aMin x) * g.K x⌋₊ + 1) ∧
    ∀ S : ℕ → ℝ → ℝ≥0∞,
      (∀ t ∈ g.gridTuples x, WideningGrid.Qualifies S x t →
        WideningGrid.value S x t ≤ WideningGrid.flooredCertExponent g S x) ∧
      (WideningGrid.flooredCertExponent g S x = 0 ∨
        ∃ t ∈ g.gridTuples x, WideningGrid.Qualifies S x t ∧
          WideningGrid.flooredCertExponent g S x = WideningGrid.value S x t) := by
  exact ⟨WideningGrid.card_gridTuples_le g x, fun S =>
    ⟨fun _ ht hq => (WideningGrid.value_le_certExponent ht hq).trans
      (WideningGrid.certExponent_le_flooredCertExponent g S x),
    WideningGrid.flooredCertExponent_eq_zero_or_eq_value g S x⟩⟩

/-- **E-V-19(a′)(ii), the array rounded down** (V.19(a′)(ii)). An array filled by the stratum
recursion (II.24) up to a size `N`, from lower bounds on the row powers, with every sum and product
rounded down and `0` at size `0`, lies below the stratum sums at every rule and every size up to
`N`.

Reading: the array is `L : V → ℕ → [0, ∞]` at one order `β`, any real number (at `β < 0` the power
of a zero row is `∞`); "rounded down" is the one inequality per entry
`L R n ≤ Σ_p ρ(p|R) · Σ_{profiles} Π_i L(S_i, n_i)` (a rounded-down sum or product is at most the
exact one), with the row powers `ρ(p|R) ≤ Q(p|R)^β`; the profile sum is the one of
`SelfLoopCensus.strataSum_root_split`. Widened: the rows are any nonnegative rows on a skeleton, and
the row powers are any lower bounds on `Q(p|R)^β` — in particular the rounded-down powers of II.34's
lower bracket rows (`bracket_row_bounds`, `bracket_row_bounds_drawnRows`), at which `P̲^β ≤ Q^β`;
`N` is any size (the certificate uses `N = ⌊ln x / a_min(x)⌋`). -/
theorem le_strataSum_of_roundedDown {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (N : ℕ)
    (L : V → ℕ → ℝ≥0∞) (ρ : (R : V) → G.Production R → ℝ≥0∞)
    (hρ : ∀ (R : V) (p : G.Production R), ρ R p ≤ ENNReal.ofReal (Q R p) ^ β)
    (h0 : ∀ R, L R 0 = 0)
    (hrec : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ N →
      L R n ≤ ∑ p : G.Production R, ρ R p *
        ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
          ∏ i, L i.1 (f.val i)) :
    ∀ (R : V) (n : ℕ), n ≤ N → L R n ≤ G.strataSum Q R n β := by
  exact Skeleton.le_strataSum_of_roundedDown G Q hQ N L ρ hρ h0 hrec

/-- **E-V-19(a′)(ii), the array rounded up** (V.19(a′)(ii)). An array filled by the stratum
recursion (II.24) up to a size `N`, from upper bounds on the row powers, with every sum and product
rounded up, lies above the stratum sums at every rule and every size up to `N`.

Reading: the array is `U : V → ℕ → [0, ∞]` at one order `β`, any real number (at `β < 0` the power
of a zero row is `∞`); "rounded up" is the one inequality per entry
`Σ_p ρ(p|R) · Σ_{profiles} Π_i U(S_i, n_i) ≤ U R n`, with the row powers `Q(p|R)^β ≤ ρ(p|R)`.
Widened: the rows are any nonnegative rows on a skeleton; the row powers are any upper bounds on
`Q(p|R)^β` — in particular the rounded-up powers of II.34's upper bracket rows
(`bracket_row_bounds`, `bracket_row_bounds_drawnRows`); the size-`0` entries are unconstrained (`0`
is one choice, since the stratum sums vanish at size `0`); `N` is any size. -/
theorem strataSum_le_of_roundedUp {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (N : ℕ)
    (U : V → ℕ → ℝ≥0∞) (ρ : (R : V) → G.Production R → ℝ≥0∞)
    (hρ : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Q R p) ^ β ≤ ρ R p)
    (hrec : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ N →
      ∑ p : G.Production R, ρ R p *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, U i.1 (f.val i) ≤ U R n) :
    ∀ (R : V) (n : ℕ), n ≤ N → G.strataSum Q R n β ≤ U R n := by
  exact Skeleton.strataSum_le_of_roundedUp G Q hQ N U ρ hρ hrec

/-- **E-V-19(a′)(iii), a rounded tuple reading is a certificate** (V.19(a′)(iii)). For every priced
grammar `Q` (every cut law of a cut pricing included), start `s`, grid and horizon `x`: given at a
grid tuple numbers `0 < ℓ ≤ S_n(β)`, `μ_+ ≥ S_n(β − u)`, `μ_− ≥ S_n(β + u′)` and any
`e_+ ≥ e^{−u(a+δ)n} μ_+/ℓ`, `e_− ≥ e^{u′(a−δ)n} μ_−/ℓ` with `e_+ + e_− < 1` and `e^{(a+δ)n} ≤ x`,
every `v` with `x^v ≤ (1 − e_+ − e_−) ℓ e^{β(a−δ)n}` satisfies `v ≤ cert_Q(x)` (the tuple qualifies
and its value is at least `v`) and `ν_Q(x) ≥ x^v`: an evaluation rounded throughout to the safe side
is itself a certificate.

Reading: binders as `rpow_flooredCertExponent_le_countingFunction_strata`; the strata are
`G.strataSum Q s`, the certificate `WideningGrid.flooredCertExponent`, `ν = G.countingFunction Q s`;
the grid tuple is `t ∈ WideningGrid.gridTuples g x` (so `x > 1`); the bounds `e_± ≥ … /ℓ` are
written multiplied out by `ℓ > 0`. That `μ_±` are positive is not a hypothesis: `S_n(β) ≥ ℓ > 0`
makes the stratum sums at the two other orders positive, and `μ_±` bound those from above.

Widened: the positivity hypothesis `hQpos` and the subcriticality hypothesis
`hQsub` are not read. -/
theorem le_flooredCertExponent_of_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (g : WideningGrid) {x : ℝ}
    (t : WideningGrid.Tuple) (ht : t ∈ g.gridTuples x) (ℓ μp μm ep em v : ℝ) (hℓ : 0 < ℓ)
    (hℓS : ENNReal.ofReal ℓ ≤ G.strataSum Q s t.n t.β)
    (hμp : G.strataSum Q s t.n (t.β - t.u) ≤ ENNReal.ofReal μp)
    (hμm : G.strataSum Q s t.n (t.β + t.u') ≤ ENNReal.ofReal μm)
    (hep : Real.exp (-(t.u * (t.a + t.δ) * t.n)) * μp ≤ ep * ℓ)
    (hem : Real.exp (t.u' * (t.a - t.δ) * t.n) * μm ≤ em * ℓ) (hsum : ep + em < 1)
    (hwin : Real.exp ((t.a + t.δ) * t.n) ≤ x)
    (hv : x ^ v ≤ (1 - ep - em) * ℓ * Real.exp (t.β * (t.a - t.δ) * t.n)) :
    WideningGrid.Qualifies (G.strataSum Q s) x t ∧ v ≤ WideningGrid.value (G.strataSum Q s) x t ∧
    v ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ∧
    x ^ v ≤ (G.countingFunction Q s x : ℝ) := by
  exact CertificateRounding.le_flooredCertExponent_of_bounds
    hQ s g ht hℓ hℓS hμp hμm hep hem hsum hwin hv

/-- **E-V-19(a′), the bracket evaluation is a certificate**. For every priced grammar `Q` (every cut
law of a cut pricing included), start `s`, grid and horizon `x`, and row bounds `P̲ ≤ Q ≤ P̄`: at a
grid tuple, fill an array at order `β` from the powers of `P̲` rounded down, and arrays at orders
`β − u` and `β + u′` from the powers of `P̄` rounded up, each by the stratum recursion up to the
tuple's size, with every sum and product rounded to the same side and `0` at size `0` below; read
`0 < ℓ ≤` the lower array at `(s, n)` and `μ_± ≥` the upper arrays at `(s, n)`. Then any `e_±`, `v`
as in (iii) give `v ≤ cert_Q(x)` and `ν_Q(x) ≥ x^v`: the rows enter only through the bounds.

Reading: binders as `rpow_flooredCertExponent_le_countingFunction_strata`; row bounds are entrywise
`P̲ ≤ Q ≤ P̄` — the bracket rows of II.34 (`bracket_row_bounds`, `bracket_row_bounds_drawnRows`) are
one instance; the arrays and rounding as in `le_strataSum_of_roundedDown` and
`strataSum_le_of_roundedUp`, read at the tuple's own orders. Widened: the arrays are filled only up
to the tuple's size `n ≤ n_cert(x)`; the upper arrays' size-`0` entries are unconstrained; `P̲` need
not be nonnegative and `P̄` need not be at most `1`.

Widened: the positivity hypothesis `hQpos` and the subcriticality hypothesis
`hQsub` are not read. -/
theorem le_flooredCertExponent_of_bracket {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (Q : G.ProdFun) (hQ : IsDrawnRows G Q)
    (g : WideningGrid) {x : ℝ}
    (Plo Phi : G.ProdFun) (hlo : ∀ (R : V) (p : G.Production R), Plo R p ≤ Q R p)
    (hhi : ∀ (R : V) (p : G.Production R), Q R p ≤ Phi R p)
    (t : WideningGrid.Tuple) (ht : t ∈ g.gridTuples x)
    (L Up Um : V → ℕ → ℝ≥0∞) (ρ ρp ρm : (R : V) → G.Production R → ℝ≥0∞)
    (hρ : ∀ (R : V) (p : G.Production R), ρ R p ≤ ENNReal.ofReal (Plo R p) ^ t.β)
    (hρp : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Phi R p) ^ (t.β - t.u) ≤ ρp R p)
    (hρm : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Phi R p) ^ (t.β + t.u') ≤ ρm R p)
    (hL0 : ∀ R, L R 0 = 0)
    (hL : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ t.n →
      L R n ≤ ∑ p : G.Production R, ρ R p *
        ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
          ∏ i, L i.1 (f.val i))
    (hUp : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ t.n →
      ∑ p : G.Production R, ρp R p *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, Up i.1 (f.val i) ≤ Up R n)
    (hUm : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ t.n →
      ∑ p : G.Production R, ρm R p *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, Um i.1 (f.val i) ≤ Um R n)
    (ℓ μp μm ep em v : ℝ) (hℓ : 0 < ℓ)
    (hℓL : ENNReal.ofReal ℓ ≤ L s t.n) (hμp : Up s t.n ≤ ENNReal.ofReal μp)
    (hμm : Um s t.n ≤ ENNReal.ofReal μm)
    (hep : Real.exp (-(t.u * (t.a + t.δ) * t.n)) * μp ≤ ep * ℓ)
    (hem : Real.exp (t.u' * (t.a - t.δ) * t.n) * μm ≤ em * ℓ) (hsum : ep + em < 1)
    (hwin : Real.exp ((t.a + t.δ) * t.n) ≤ x)
    (hv : x ^ v ≤ (1 - ep - em) * ℓ * Real.exp (t.β * (t.a - t.δ) * t.n)) :
    v ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ∧
    x ^ v ≤ (G.countingFunction Q s x : ℝ) := by
  exact CertificateRounding.le_flooredCertExponent_of_bracket
    hQ s g hlo hhi ht hρ hρp hρm hL0 hL hUp hUm hℓ
    hℓL hμp hμm hep hem hsum hwin hv

/-- **E-V-19(a′)′, the cost of the strata** (V.19(a′)′). II.24's recursion in
convolution form — each production's offspring folded in one reference at a time — gives exactly the
stratum sums at every rule and every size up to `N`, at every real order `β`, and filling it to size
`N` takes at most `2N²‖G‖` sums and products, `‖G‖` the total size of the productions.

Reading: `G.size` is `‖G‖` (one per production plus one per occurrence of a rule on its right side,
with multiplicity); `G.strataConv Q β` is the array of V.19(a′)′ (rule strata, `0` at size `0`;
`partialConv` the partial arrays, references in a fixed order); `G.strataConvOps N` counts the sums
and products of the recursion's formulas, each entry once, the row powers given — a count of the
steps of an explicit recursion, exact arithmetic one unit per operation, not a running time. The
rows are any nonnegative rows; at `β < 0` the power of a zero row is `∞`, in the array and in the
sums alike. -/
theorem strataConv_eq_strataSum_and_strataConvOps_le {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (N : ℕ) :
    (∀ (R : V) (n : ℕ), n ≤ N → G.strataConv Q β R n = G.strataSum Q R n β) ∧
      G.strataConvOps N ≤ 2 * N ^ 2 * G.size := by
  exact ⟨G.strataConv_eq_strataSum Q hQ N, G.strataConvOps_le N⟩

/-- **E-V-24(a), the nodes per distinct derivation** (V.24(a)). If `U(N) = N^{1−o(1)}` almost surely
and the stage laws used up to `N` have expected size from the start at most `N^{o(1)}`, then the
number of generated nodes is `N^{1+o(1)}` and the nodes per distinct derivation are `N^{o(1)}`
almost surely.

Reading: the run is the law-generic one of V.18 (any checkpoint sequence `N`, independent draws, a
deterministic sequence of stage laws): `U(N) = N^{1−o(1)}` is `ln U(N)/ln N → 1` almost surely; "the
stage laws used up to `N` have expected size at most `N^{o(1)}`" is
`ln (expected size of the law drawn at index n)/ln n → 0`, the expected size being the expected
number of applying nodes (`lawMeanSize`), finite at every index (`hfin`); "the number of generated
nodes" is `nodesUpto`, the total applying nodes of the first `N` derivations drawn; `N^{1+o(1)}` and
`N^{o(1)}` are the corresponding logarithmic limits.

Widened: the slack-checkpoint hypothesis `hN` (and with it its slack `σ`) is not
read. -/
theorem ae_tendsto_log_nodeCount {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (hfin : ∀ n, lawMeanSize G s (law (StageClock.stageOf N n)) ≠ ⊤)
    (hsize : Tendsto (fun n : ℕ =>
        Real.log (lawMeanSize G s (law (StageClock.stageOf N n))).toReal / Real.log n)
      atTop (𝓝 0))
    (hU : ∀ᵐ ω ∂StageClock.sweepMeasure N law,
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1)) :
    ∀ᵐ ω ∂StageClock.sweepMeasure N law,
      Tendsto (fun n : ℕ => Real.log (nodesUpto G s n ω) / Real.log n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ =>
          Real.log (nodesUpto G s n ω / ProbabilityTheory.Occupancy.distinctCountUpto n ω)
              / Real.log n)
        atTop (𝓝 0) := by
  exact NodeCostExponent.ae_tendsto_log_nodeCount G s N law hfin hsize hU

/-! ### V.24(b), (d): the cost at the flat base; the rigid witness

V.24(b) and V.24(d). V.24(c) is stated after `witness_tiedBranchGrammar_discoveryExponent_eq`, whose
witness skeleton it reads. Conventions as in the section below: an admissible grammar is
`G.Productive`, `G.IsPreconditioned s`; a base is proper, strictly positive, subcritical rows `P`
with law `Pm`; the repeat measure is any `R : RepeatMeasure` on `Der(s)` (V.D13(b)); the sweep is
the recursion over the stages at the length-bound cap
`CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` on a clock with slack; the run is
`StageClock.sweepMeasure N law`; "the stage laws used up to the count `n`" are the laws of the draws
of index `i < n` (`StageClock.stageOf`, draws indexed from `0`), as in `ae_tendsto_log_nodeCount`.
-/

section SweepCost

/-- **The frontier of stage `j` of the sweep** (an abbreviation of library objects, local to this
file): the library `CappedRamp.truncationLevel` at the length-bound cap `RatioCap.size` of stage `j`
of the stage laws `CappedRamp.stageLaws RatioCap.size` over the repeat measure `R`, against the
history of the earlier stages and with the stage's own draw count (the frontier `𝒥_j`, V.D16; it is
`CappedRamp.stageFrontier RatioCap.size` of those stage laws). -/
noncomputable abbrev sweepFrontier {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) : ℕ :=
  CappedRamp.truncationLevel CappedRamp.RatioCap.size
      Pm DerivationLaw.nodeCount R δ η
    (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j)
    (StageClock.stageDrawCount N (N (j + 1)) j)

/-- **The strength of stage `j` of the sweep** (an abbreviation of library objects, local to this
file): the library least strength `Ramp.leastStrength` meeting the budget `δ` on the reading of the
repeat measure `R`, in the family truncated at the stage's frontier `sweepFrontier`, against the
history of the stage laws `CappedRamp.stageLaws RatioCap.size` and the stage's draw count (the
strength `λ_j = λ_j(𝒥_j)`, V.D15, in `[0, ∞]`; it is `CappedRamp.stageStrength RatioCap.size` of
those stage laws). -/
noncomputable abbrev sweepStrength {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) : ℝ≥0∞ :=
  Ramp.leastStrength Pm DerivationLaw.nodeCount
    (sweepFrontier G s Pm R δ η N j : ℕ∞) R
    (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j)
    (StageClock.stageDrawCount N (N (j + 1)) j) δ

/-- **E-V-24(b), the upper bounds** (V.24(b), (j), with I.D18, V.D13(b), V.D15, V.D16). Let the
base be the flat base (I.D18) and let a non-rigid cyclic component be
reachable from `s` (II.16(a)). Then along the sweep, at every repeat measure, every stage law used
up to `N` has strength, relative entropy from the base, frontier and expected size `O(ln N)`. The
constants depend on the grammar, the repeat measure, `δ` and `ε_tr` only.

Reading: admissible grammar as in the conventions above; the flat base is the pricing output
`G.chart G.unitCharge (G.boltzmannShares s)` of its share vector at the unit charge (E-I-29(d): it
is the flat law at `x_U`, `G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)`); its law is the
derivation measure of these rows under some proof that they are proper (`∃ hPp`; the measure does
not depend on the proof); that the rows are proper, strictly positive and subcritical is not assumed
— it holds at the flat base once a cyclic component is reachable (E-I-29(d), E-I-30(b): `x_U` lies
below the singular point) and is derived in the proof; "a non-rigid cyclic component reachable from
`s`" is some `C ∈ Condensation.cycComponents G` with a rule in `downClosure G s` (`ReachesSet`) and
`¬ Condensation.IsRigid G C` (II.D9, as E-II-16 reads it); the repeat measure is any
`R : RepeatMeasure` on `Der(s)`, fixed before the constant; the sweep is the one at the length-bound
cap (`CappedRamp.RatioCap.size`, V.D16); "`O(ln N)` with constants depending on the grammar, the
repeat measure, `δ` and `ε_tr` only" is: one `C > 0`, chosen after `R` and before the clock, such
that for every clock with slack, for all large counts `n` (the threshold may depend on the clock),
every stage law used up to `n` has strength, relative entropy, frontier and expected size at most
`C ln n`; the strength is `sweepStrength` (in `[0, ∞]`, so the bound also says it is finite), the
frontier `sweepFrontier`, the relative entropy `InformationTheory.discreteRelEntropy` from the
base's law, the expected length `lawMeanSize` (the expected number of production applications). The
bound on the frontier holds at every repeat measure and uses no bound on its gradient; it comes from
the size bound `κ°_𝒥` of the cap. -/
theorem size_flatBase_sweep_log_upper {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ Condensation.cycComponents G, ReachesSet G s C ∧ ¬ Condensation.IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        sweepStrength G s Pm R δ η N (StageClock.stageOf N i) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        (sweepFrontier G s Pm R δ η N (StageClock.stageOf N i) : ℝ) ≤ C * Real.log n ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i)) ≤
          ENNReal.ofReal (C * Real.log n) := by
  exact Skeleton.size_flatBase_sweep_log_upper hG hpre hnr P hflat Pm hPm R hδ hδ1 hη

/-- **E-V-24(b), the lower bound on the expected size** (V.24(b)). At the flat
base with a non-rigid cyclic component reachable from `s`, along the sweep at every repeat measure
the stage law in force at count `N` has expected size at least `c ln N`. The constant depends on
the grammar, the repeat measure, `δ` and `ε_tr` only.

Reading: as `size_flatBase_sweep_log_upper` (any repeat measure `R`, fixed before the constant). The
clause reads the floor on "the stage law in force at count `N`" (stage `0`'s law, used at every
count, keeps its own): the law of the draw of index `n` (`StageClock.stageOf N n`, as
`ae_tendsto_log_nodeCount` reads "the law drawn at index `n`") has expected size (`lawMeanSize`) at
least `c ln n`, for one `c > 0` chosen before the clock and all large `n` (threshold depending on
the clock). -/
theorem ratioCap_flatBase_sweep_log_lower {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ Condensation.cycComponents G, ReachesSet G s C ∧ ¬ Condensation.IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * Real.log n) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N n)) := by
  exact Skeleton.ratioCap_flatBase_sweep_log_lower hG hpre hnr P hflat Pm hPm
      CappedRamp.RatioCap.size R hδ hδ1 hη

/-- **E-V-24(b), the node count** (V.24(b), with V.17(b)). At the flat base with
a non-rigid cyclic component reachable from `s`, along the sweep at every repeat measure the
expected number of nodes generated through `N` is `Θ(N ln N)` while `𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`
(V.17(b)): logarithmically many nodes per new derivation. The constants depend on the grammar, the
repeat measure, `δ` and `ε_tr` only.

Reading: as `size_flatBase_sweep_log_upper` (any repeat measure `R`, fixed before the constants);
"the nodes generated through `N`" is the local `nodesUpto` (the production applications of the first
`N` draws), its expectation the lower integral under the run `StageClock.sweepMeasure N law`,
`law = CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N`; `Θ(N ln N)` is: `c, C > 0` chosen
before the clock with `c n ln n ≤ 𝔼[nodes through n] ≤ C n ln n` for all large `n`;
"`𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`" is stated at every `n ≥ N_1` in the form of E-V-17(b) (there at every
base with a cyclic reach); "logarithmically many nodes per new derivation" is the quotient of the
two and is not a separate proposition. -/
theorem ratioCap_flatBase_sweep_nodes {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ Condensation.cycComponents G, ReachesSet G s C ∧ ¬ Condensation.IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N) := by
  exact Skeleton.ratioCap_flatBase_sweep_nodes hG hpre hnr P hflat Pm hPm
      CappedRamp.RatioCap.size R hδ hδ1 hη

/-- **E-V-24(d), witness** (V.24(d)). One derivation per length. With one derivation per
length, `U(N) ≤ x + #{i ≤ N : |τ_i| ≥ x}` for every `x`, so `𝔼 U(N) ≤ 2 (N ℓ)^{1/2}` with `ℓ` the
largest expected size of the stage laws used, and the budget forces `ℓ ≥ (1 − δ)² N/4` at every
checkpoint `N = N_{j+1}`, at every repeat measure.

`witness_chainTruncationGrammar_truncationLevel_linear` states on `S → a⟨S⟩ | b` that `U(N)` is at
most the largest length drawn, with a lower bound on the frontier that is linear in the count when
`δ < 1 − 1/e`; this theorem bounds `𝔼 U(N)` by the expected sizes and the lengths from below.
Reading: "with one derivation per size" is stated for every productive
grammar with at most one derivation of each size from `s` (`DerivationSizeCount.exactCount G s n ≤
1`; the grammar of `witness_chainTruncationGrammar_truncationLevel_linear` among them) — the
clause's witness class, not one grammar; `x` is a real `x ≥ 0` (a threshold on lengths; at `x < 0`
the bound is false); `#{i ≤ N : …}` is over the first `N` draws (indices `0 ≤ i < N`); the first
clause is pathwise, for every sequence of draws; the second is for every run (any clock with slack,
any stage laws on `Der(s)`), with "`ℓ` the largest expected size of the stage laws used" read as:
every `ℓ` bounding the expected sizes (`lawMeanSize`) of the laws of the draws `i < N` (equivalent
to the largest); "the budget forces `ℓ ≥ (1 − δ)² N/4`" is read along the sweep
(`CappedRamp.stageLaws RatioCap.size` over any repeat measure `R`, any base, `δ ∈ (0, 1)`, `η > 0`,
a cyclic component reachable so that the budget binds, E-V-17(b)) at every checkpoint `N = N_{j+1}`
(where the budget and domination (M1) give `𝔼 U(N_{j+1}) ≥ (1 − δ)N_{j+1}`): some law used up to
`N_{j+1}` has expected size at least `(1 − δ)² N_{j+1}/4`.
Widened: the preconditioning hypothesis `hpre` is not read; productivity is read by the budget's
clause only.

Kept, though the proof does not read it: that the checkpoints have slack, in the second clause. A
staged run is read on a clock with slack, here as in the third clause. -/
theorem lawMeanSize_stageLaws_linear_of_exactCount_le_one {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (hone : ∀ n : ℕ, DerivationSizeCount.exactCount G s n ≤ 1) :
    (∀ (n : ℕ) (ω : ℕ → G.Derivation s) (x : ℝ), 0 ≤ x →
      ProbabilityTheory.Occupancy.distinctCountUpto n ω ≤
        x + (((Finset.range n).filter
          fun i => x ≤ (DerivationLaw.nodeCount (ω i) : ℝ)).card : ℝ)) ∧
    (∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ (law : ℕ → ProbabilityMeasure (G.Derivation s)) (n : ℕ) (ℓ : ℝ),
        (∀ i < n, lawMeanSize G s (law (StageClock.stageOf N i)) ≤ ENNReal.ofReal ℓ) →
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N law ≤
          2 * Real.sqrt (n * ℓ)) ∧
    (G.Productive → ∀ (P : G.ProdFun) (hPp : G.IsProperLaw P), G.IsPositiveLaw P →
      G.IsSubcriticalLaw P →
      ∀ Pm : ProbabilityMeasure (G.Derivation s),
        (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s →
      ¬ Condensation.IsAcyclicBelow G s →
      ∀ R : RepeatMeasure (G.Derivation s),
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        ∃ i < N (j + 1), ENNReal.ofReal ((1 - δ) ^ 2 * N (j + 1) / 4) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i))) := by
  exact (Skeleton.one_size_witness s hone).imp_right fun h =>
    h.imp_right fun h hG P hPp hPpos hPsub Pm hPm hcyc R => h hG P hPp hPpos hPsub Pm hPm hcyc
    CappedRamp.RatioCap.size R

end SweepCost

/-! ### The ramp on the counter skeleton and the run

Statements V.25, V.27, V.28, V.29, V.30, V.17, V.20, V.22, V.31, in this order. V.24(b) and V.24(d)
are stated above, V.17(c) and V.24(c) below in this section, and V.20(c) and the rest of V.24 in
later sections. The size tilt is stated in Chapter I (I.37), the length tables, unranking and the
most probable derivations in Chapter II (`derivationMeasure_nodeCount_eq_strataSum_one`, II.48,
II.49).

Conventions of this section (each statement's `Reading:` repeats the ones it uses):
* **Admissible grammar.** The charge-free clauses `G.Productive`,
  `G.IsPreconditioned s` (every rule reachable from the start); a charge enters only where a
  pricing is read, as `IsPositiveCharge` (every production is active on a preconditioned skeleton).
* **Base.** Rows `P` proper, strictly positive and subcritical on `G`: by the chart at every charge
  (I.21, I.22) these are exactly the laws a pricing of `G`, full or cut, draws on `G`, so every base
  is covered. Its law is `Pm`, the derivation measure `G.derivationMeasure P hPp s` read as a
  probability measure (`hPm`).
* **Lengths and families.** `|τ| = DerivationLaw.nodeCount τ`; `F_𝒥(P)` is
  `ClassInvariantLaw.IsMember Pm (truncatedSize nodeCount J)` with `J : ℕ∞` (`J = ⊤` is `F(P)`,
  `isMember_truncatedSize_top_iff`); a closure member is `IsClosureMember`; relative entropy is
  `discreteRelEntropy`.
* **Stage.** A clock `N` with `StageClock.IsSlackCheckpoints N σ` (V.D9(a); stage `0` absorbs
  the draws below `N 0`, V.D9(f)); a stage `j`, ending at the count `N (j + 1)`; history laws
  `law i` (`i < j`, any probability laws on `Der(s)`); the history `hist =
  StageClock.earlierStages N law j` and the stage's draw count `nj = n_j =
  StageClock.stageDrawCount N (N (j + 1)) j`, bound by the equations `hhist`, `hnj`.
  The repeat measure is any `R : RepeatMeasure` on `Der(s)`; `ℛ(N; Q)` is
  `R.reading hist Q nj`, `ℛ_d(N; Q)` is `R.perDraw hist Q nj`; the expected repeat fraction
  `rep(N; Q)` is `(hist.extend Q nj).repeatFraction`.
* **Ramp.** `Q_{λ,𝒥}` is `Ramp.truncatedProjection Pm nodeCount J R hist nj λ`, the chosen
  minimiser of `KL(· ‖ P) + λ·ℛ_d` over `F_𝒥(P)` (E-V-27(a) says it is the unique one); `λ : ℝ≥0`.
* **Reach.** "A cyclic component is reachable from `s`" is `¬ Condensation.IsAcyclicBelow G s`; "`R`
  lies in a cyclic component" is `¬ Condensation.IsAcyclicComponent G R`.
* **Pricing coordinates.** Nothing here edits a probability: families, ramps and tilts are laws
  NAMED by a property; what is installed is a share vector (`chart`, `chartInv`); a stage law is
  drawn from the counter skeleton's conditional rows, whose door share vector `counterShares`
  (V.30(c)) is a theorem's object, never formed; rows appear only as pricing outputs, as the rows
  that name a target law, or as the rows a draw law is drawn from.
-/

section RampCounterEnumeration

open scoped NNReal

/-- **A return rate of rows `Q` against rows `P` at a rule `R`** (an abbreviation of library
objects, local to this file): `x` carries the length factor `f^R_n = Q_R(τ)/P_R(τ)` geometrically
along the returns of `R` — for every context size `m` of `R` (the size of a completed return of `R`,
`Skeleton.returnSizes Finset.univ R`: the production applications of a derivation from `R` outside a
proper sub-derivation from `R`) and every two derivations from `R` whose lengths differ by `m`, the
likelihood ratios differ by the factor `x^m`. -/
abbrev IsReturnRate {V : Type*} [Fintype V] (G : Skeleton V) (P Q : G.ProdFun) (R : V)
    (x : ℝ) : Prop := Skeleton.IsRatioReturnRate G P Q R x

/-- **Witness skeleton of V.25(e) (first grammar) and of V.25(c)'s small frontier** (local to this
file):
rules `s = 0`, `A = 1`; `s → a | ⟨A⟩` (productions `0`, `1`), `A → ⟨A⟩ | b` (productions `0`,
`1`). -/
abbrev selfLoopTailGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (R = 0 ∧ p.val = 1 ∧ S = 1) ∨ (R = 1 ∧ p.val = 0 ∧ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton of V.25(e) (second grammar)** (local to this file): rules `s = 0`, `A = 1`,
`A' = 2`, `B = 3`, `B' = 4`, `D = 5`; `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A'⟩ | a`, `A' → ⟨A⟩`,
`B → ⟨B'⟩ | ⟨D⟩`, `B' → ⟨B⟩`, `D → d` (productions numbered in the order written). -/
abbrev parityComponentGrammar : Skeleton (Fin 6) where
  Production R := Fin (![2, 2, 1, 2, 1, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 3) ∨
      (R = 1 ∧ p.val = 0 ∧ S = 2) ∨ (R = 2 ∧ S = 1) ∨ (R = 3 ∧ p.val = 0 ∧ S = 4) ∨
      (R = 3 ∧ p.val = 1 ∧ S = 5) ∨ (R = 4 ∧ S = 3) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton of V.17(d)** (local to this file): one rule `S = 0`; `S → a⟨S⟩ | b`
(productions
`0`, `1`). -/
abbrev chainTruncationGrammar : Skeleton (Fin 1) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p.val = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton of V.22** (local to this file): rules `S = 0`, `A = 1`, `B = 2`;
`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃` (productions numbered in the
order written). -/
abbrev tiedBranchGrammar : Skeleton (Fin 3) where
  Production R := Fin (![2, 2, 5] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val = 0 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-! #### The family — V.25 -/

/-- **E-V-25(a)** (V.25(a)). On a productive skeleton `G`, let `P` be any rows
on `G` (the law of a base `B` among them) and `Q` strictly positive rows on `G` (the pricing of `G`
at some share vector and charge, I.21, among them) with `Q ∈ F(P)` (agreeing with `P` within
every size from `s`). Then `Q` agrees with `P` within every size from every rule `R` reachable
from `s`: `Q_R(τ)/P_R(τ) =: f^R_{|τ|}` depends on `|τ|` alone.

Reading: `G` is productive (`G.Productive`); `P` and `Q` are any rows on `G`, `Q` strictly positive
(a base's rows and the pricings of `G`, I.21, are instances); "`Q ∈ F(P)`, agreeing with `P` within
every size from `s`" is the rows-level `G.AgreeWithinSizes P Q s` (one factor per size carries
`P`'s likelihoods to `Q`'s: at proper, strictly positive rows this is membership of `Q`'s law in
`F(P)`, the normaliser being `1`); the conclusion is the same agreement from every rule `R` with
`G.Reach s R`.
Widened: `hpre`, `hPp`, `hPpos`, `hPsub`, `hQp` and `hQsub` (preconditioning,
and properness, positivity and subcriticality of `P` and of `Q`) and the
`[DecidableEq V]` instance are not read. -/
theorem agreeWithinSizes_of_reach {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (Q : G.ProdFun)
    (hQpos : G.IsPositiveLaw Q)
    (hQP : G.AgreeWithinSizes P Q s) :
    ∀ R : V, G.Reach s R → G.AgreeWithinSizes P Q R := by
  exact fun _ h => Skeleton.agreeWithinSizes_of_reach hG hQpos hQP h

/-- **E-V-25(b)** (V.25(b)). On a productive skeleton, with strictly positive rows `P` and `Q` and
`Q ∈ F(P)` (as in `agreeWithinSizes_of_reach`): for every reachable `R` and every *return* of `R` —
a derivation from `R` containing a derivation from `R` as a proper sub-derivation, its *context
size* `m` the number of nodes outside the inner derivation — there is `x^ret_R > 0` with
`f^R_{n+m} = (x^ret_R)^m f^R_n` for every attainable `n` of `R` and every context size `m` of `R`;
`x^ret_R` is the same on all rules of a cyclic component, reachable from `s` or not.

Reading: as `agreeWithinSizes_of_reach`, with `P` strictly positive too; the context sizes of `R`
are the sizes of the completed returns of `R` (`G.returnSizes Finset.univ R`; the degenerate return
of size `0` is harmless, `x^0 = 1`); "`x^ret_R` carries `f^R` geometrically" is the local
`IsReturnRate G P Q R x`, read on the likelihood ratios of two derivations from `R` whose lengths
differ by a context size (the ratio depends on the length alone by (a)); "the same on all rules of
a cyclic component" is: any two return rates at two rules of one cyclic component
(`Condensation.cycComponents`) are equal (a return rate at a rule of a cyclic component is unique, a
return of
positive length existing there).
Widened: `hpre`, `hPp`, `hPsub`, `hQp` and `hQsub` (preconditioning,
and properness and subcriticality of `P` and of `Q`) are not read. -/
theorem exists_isReturnRate_of_reach {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPpos : G.IsPositiveLaw P)
    (Q : G.ProdFun)
    (hQpos : G.IsPositiveLaw Q)
    (hQP : G.AgreeWithinSizes P Q s) :
    (∀ R : V, G.Reach s R → ∃ x : ℝ, 0 < x ∧ IsReturnRate G P Q R x) ∧
    ∀ C ∈ Condensation.cycComponents G, ∀ R ∈ C, ∀ R' ∈ C,
      ∀ x x' : ℝ, 0 < x → 0 < x' → IsReturnRate G P Q R x → IsReturnRate G P Q R' x' →
        x = x' := by
  exact ⟨fun _ h => Skeleton.exists_isRatioReturnRate_of_reach s hG hPpos hQpos hQP h, fun _
      hC _ hR _ hR' _ _ hx hx' h h' => Skeleton.IsRatioReturnRate.eq_of_mem_cycComponents hG
      hPpos hQpos hC hR hR' hx hx' h h'⟩

/-- **E-V-25(c)** (V.25(c)). Hence, when a cyclic component is reachable from
`s`, the ramp at any strength `λ > 0` (V.D14; its factor `exp(−λ ς_n)` has `ς_n > 0` and
`ς_n → 0`, so it is not geometric along any return) is the pricing of no share vector on `G` at
any charge; the stage law, the TRUNCATED ramp, is realised on the counter skeleton (V.30) and by
(b) is a pricing of `G` only when its factor is constant along every size realised through a
cyclic component — which can happen at a small frontier
(`witness_selfLoopTailGrammar_chart_eq_truncatedProjection`). At every repeat measure.

Reading: base, clock, stage and history as in the section conventions (the draws of every stage of
a slack clock number at least two, which with (M3) makes `ς_n > 0`); the repeat measure is any
`R : RepeatMeasure` on `Der(s)` (V.D13(b)); the ramp at `λ` is
`Ramp.truncatedProjection Pm nodeCount ⊤ R hist nj λ`, the truncated ramp at a frontier
`J : ℕ` the same at `J`; "the pricing of the share vector `m` at the charge `γ`" is
`G.derivationMeasure (G.chart γ m) hm s` at a positive charge `γ`, a share vector `m` and any proof
`hm` that the output is proper; "its factor is constant along every size realised through a
cyclic component" is: any two derivations from `s` each having a node at a rule of a cyclic
component carry the same likelihood ratio `Q(τ)/P(τ)`. "Realised on the counter skeleton" is
E-V-30(c) and is not restated. The ramp at `λ` exists and is unique (E-V-27(a)), so the chosen
minimiser is the ramp.
Widened: the preconditioning hypothesis `hpre` is not read. -/
theorem derivationMeasure_chart_ne_truncatedProjection_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    (∀ lam : ℝ≥0, 0 < lam → ∀ γ m : G.ProdFun, G.IsPositiveCharge γ → G.IsShareVector m →
      ∀ hm : G.IsProperLaw (G.chart γ m),
        G.derivationMeasure (G.chart γ m) hm s ≠
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam :
            Measure (G.Derivation s))) ∧
    ∀ (J : ℕ) (lam : ℝ≥0) (γ m : G.ProdFun), G.IsPositiveCharge γ → G.IsShareVector m →
      ∀ hm : G.IsProperLaw (G.chart γ m),
        G.derivationMeasure (G.chart γ m) hm s =
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
              Measure (G.Derivation s)) →
          ∀ τ τ' : G.Derivation s,
            (∃ x : DerivationNodes.Node τ, ¬ Condensation.IsAcyclicComponent G x.rule) →
            (∃ x : DerivationNodes.Node τ', ¬ Condensation.IsAcyclicComponent G x.rule) →
              τ.prob (G.chart γ m) / τ.prob P = τ'.prob (G.chart γ m) / τ'.prob P := by
  exact ⟨Skeleton.derivationMeasure_chart_ne_truncatedProjection_top_of_stage hG hPp hPpos
      hPsub Pm hPm R hN hhist hnj hcyc, fun J lam _ _ hγ hm hwp heq τ τ' hτ hτ' =>
      Skeleton.ratio_eq_of_derivationMeasure_eq_rampTruncatedProjection hG hPp hPpos hPsub
      Pm hPm R hist nj J lam hwp (ChargedChartBijection.chart_mem hG hγ hm).2.1
      (ChargedChartBijection.chart_mem hG hγ hm).2.2 heq τ τ' hτ hτ'⟩

/-- **E-V-25(c), witness (a small frontier)** (V.25(c), "which can happen at a small frontier"). On
`s → a | ⟨A⟩`, `A → ⟨A⟩ | b` a cyclic component is reachable, and at every base, repeat measure,
history, stage draw count and strength the truncated ramp at the frontier `2` is the pricing of `G`
at a share vector, at every positive charge.
Reading: the skeleton is `selfLoopTailGrammar` (`s = 0`); the base as in the section conventions;
the history `hist` of `j` earlier draws and the stage draw count `nj` are arbitrary (no clock is
read); the repeat measure is any `R : RepeatMeasure` on `Der(0)`; the truncated ramp at `2` is
`Ramp.truncatedProjection Pm nodeCount 2 R hist nj λ`; "a pricing of `G`" is the derivation measure
of `chart γ m` at a share vector `m`. The sizes through the cyclic `{A}` are `2, 3, …`, all in the
saturated class of the frontier `2`, so the factor is constant along them. A sweep whose frontier is
`2` on this grammar is in `witness_selfLoopTailGrammar_strength_dip`.
Widened: the slack-checkpoint hypothesis `hN`, the history identification `hhist`
and the stage-count identification `hnj` (and with them the clock `N`, its slack `σ` and the stage
laws `law`) are not read. -/
theorem witness_selfLoopTailGrammar_chart_eq_truncatedProjection (P : selfLoopTailGrammar.ProdFun)
    (hPp : selfLoopTailGrammar.IsProperLaw P) (hPpos : selfLoopTailGrammar.IsPositiveLaw P)
    (hPsub : selfLoopTailGrammar.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (selfLoopTailGrammar.Derivation 0))
    (hPm : (Pm : Measure (selfLoopTailGrammar.Derivation 0)) =
      selfLoopTailGrammar.derivationMeasure P hPp 0)
    (j : ℕ)
    (hist : Occupancy.DrawFamily (selfLoopTailGrammar.Derivation 0) (Fin j))
    (nj : ℕ)
    (R : RepeatMeasure (selfLoopTailGrammar.Derivation 0)) :
    ¬ Condensation.IsAcyclicBelow selfLoopTailGrammar 0 ∧
    ∀ (lam : ℝ≥0) (γ : selfLoopTailGrammar.ProdFun), selfLoopTailGrammar.IsPositiveCharge γ →
      ∃ m : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsShareVector m ∧
        ∃ hm : selfLoopTailGrammar.IsProperLaw (selfLoopTailGrammar.chart γ m),
          selfLoopTailGrammar.derivationMeasure (selfLoopTailGrammar.chart γ m) hm 0 =
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount 2 R hist nj lam :
              Measure (selfLoopTailGrammar.Derivation 0)) := by
  exact ⟨SelfLoopTailWitness.not_isAcyclicBelow_zero, fun lam γ hγ =>
      RampWitnesses.exists_pricing_eq_truncatedProjection_two P hPp hPpos hPsub Pm hPm hist nj R lam
      γ hγ⟩

/-- **E-V-25(d)** (V.25(d)). On a productive skeleton, with strictly positive rows `P` and `Q` and
`Q ∈ F(P)` (as in `exists_isReturnRate_of_reach`): for `R`, `R'` in cyclic components,
`x^ret_R = x^ret_{R'}` whenever `R'` is reachable from `R`, whether or not `s` reaches them (a
return of `R'` inside a derivation from `R` and a return of `R` around it realise a common length),
so every cyclic component reachable from a cyclic component shares its rate, and a grammar whose
reachable cyclic components lie on one chain has one rate on the bare skeleton.

Reading: as `exists_isReturnRate_of_reach`; "`R` in a cyclic component" is
`¬ Condensation.IsAcyclicComponent G R`, with no reachability from `s` asked of `R` or `R'`;
"`R'` reachable from `R`" is `G.Reach R R'`; `x^ret_R = x^ret_{R'}` is: any return rate at `R`
equals any return rate at `R'`; "the reachable cyclic components lie on one chain" is: of any two
rules of cyclic components reachable from `s`, one reaches the other; "one rate" is one `x > 0`
that is a return rate at every such rule.
Widened: `hpre`, `hPp`, `hPsub`, `hQp` and `hQsub` (preconditioning,
and properness and subcriticality of `P` and of `Q`) are not read. -/
theorem isReturnRate_eq_of_reach {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPpos : G.IsPositiveLaw P)
    (Q : G.ProdFun)
    (hQpos : G.IsPositiveLaw Q)
    (hQP : G.AgreeWithinSizes P Q s) :
    (∀ R R' : V, ¬ Condensation.IsAcyclicComponent G R → ¬ Condensation.IsAcyclicComponent G R' →
      G.Reach R R' → ∀ x x' : ℝ, 0 < x → 0 < x' →
        IsReturnRate G P Q R x → IsReturnRate G P Q R' x' → x = x') ∧
    ((∀ R R' : V, ¬ Condensation.IsAcyclicComponent G R → ¬ Condensation.IsAcyclicComponent G R' →
        G.Reach s R → G.Reach s R' → G.Reach R R' ∨ G.Reach R' R) →
      ∃ x : ℝ, 0 < x ∧ ∀ R : V, ¬ Condensation.IsAcyclicComponent G R → G.Reach s R →
        IsReturnRate G P Q R x) := by
  exact ⟨fun _ _ hR hR' hRR' _ _ hx hx' h h' =>
      Skeleton.IsRatioReturnRate.eq_of_reach_of_not_isAcyclicComponent hG hPpos hQpos hR hR'
      hRR' hx hx' h h', Skeleton.exists_isRatioReturnRate_forall_of_chain s hG hPpos hQpos
      hQP⟩

/-- **E-V-25(e), first witness** (V.25(e)). The family on the bare skeleton can
be larger than the tilts. On `s → a | ⟨A⟩`, `A → ⟨A⟩ | b`: one derivation per size, so the
pricing of every share vector on the skeleton is a member; rows `(q, 1−q)` at `s` and `(t, 1−t)` at
`A` against the base's `(p, 1−p)`, `(r, 1−r)` give the factor `q/p` at length `1` and a geometric
factor of rate `t/r` from length `2` on — two parameters against the tilt's one, the length-`1`
derivation being tied to no other.

Reading: the skeleton is `selfLoopTailGrammar` (`s = 0`, `A = 1`; production `0` of `s` is `a`,
production `0` of `A` is `⟨A⟩`); "one derivation per size" is the exact count, `1` at every length
`n ≥ 1` and `0` at `0`; a base is proper, strictly positive, subcritical rows `P`; the pricing of a
share vector `m` at a positive charge `γ` is `chart γ m`, and "is a member" is
`AgreeWithinSizes P (chart γ m) s`; the rows `(p, 1−p)`, `(r, 1−r)` are the base's and `(q, 1−q)`,
`(t, 1−t)` the output rows of the pricing; the factor at a derivation is the ratio of its
likelihoods. "Two parameters against the tilt's one" is stated as a computed instance: against the
base with every row `(1/2, 1/2)`, the pricing whose output has rows `(1/2, 1/2)` at `s` and
`(1/4, 3/4)` at `A` exists at every positive charge, is a member, and is the size tilt of the base
at no real `x` (its factor is `1` at length `1` and `(3/2)·2^{−k}` at length `k + 2`, not geometric
from length `1`).

Kept, though the proof does not read it: that `P` is proper and subcritical, that `γ` and `m` are
a charge and a share vector, and that `q` and `t` lie in `(0, 1)`. The witness is about pricings
and bases, and `q` and `t` are probabilities that the pricing puts out. -/
theorem witness_selfLoopTailGrammar_chart_ne_sizeTiltRows :
    (∀ n : ℕ, DerivationSizeCount.exactCount selfLoopTailGrammar 0 n = if 1 ≤ n then 1 else 0) ∧
    (∀ P : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsProperLaw P →
      selfLoopTailGrammar.IsPositiveLaw P → selfLoopTailGrammar.IsSubcriticalLaw P →
      ∀ γ m : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsPositiveCharge γ →
        selfLoopTailGrammar.IsShareVector m →
          selfLoopTailGrammar.AgreeWithinSizes P (selfLoopTailGrammar.chart γ m) 0) ∧
    (∀ p q r t : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → 0 < r → r < 1 → 0 < t → t < 1 →
      ∀ P : selfLoopTailGrammar.ProdFun,
        (∀ e : selfLoopTailGrammar.Production 0, P 0 e = if e.val = 0 then p else 1 - p) →
        (∀ e : selfLoopTailGrammar.Production 1, P 1 e = if e.val = 0 then r else 1 - r) →
      ∀ γ m : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsPositiveCharge γ →
        selfLoopTailGrammar.IsShareVector m →
        (∀ e : selfLoopTailGrammar.Production 0,
          selfLoopTailGrammar.chart γ m 0 e = if e.val = 0 then q else 1 - q) →
        (∀ e : selfLoopTailGrammar.Production 1,
          selfLoopTailGrammar.chart γ m 1 e = if e.val = 0 then t else 1 - t) →
        ∀ τ : selfLoopTailGrammar.Derivation 0,
          (DerivationLaw.nodeCount τ = 1 →
            τ.prob (selfLoopTailGrammar.chart γ m) = q / p * τ.prob P) ∧
          ∀ k : ℕ, DerivationLaw.nodeCount τ = k + 2 →
            τ.prob (selfLoopTailGrammar.chart γ m) =
              (1 - q) * (1 - t) / ((1 - p) * (1 - r)) * (t / r) ^ k * τ.prob P) ∧
    ∀ γ : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsPositiveCharge γ →
      ∃ m : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsShareVector m ∧
        (∀ (R : Fin 2) (e : selfLoopTailGrammar.Production R), selfLoopTailGrammar.chart γ m R e =
          if R = 0 then 1 / 2 else if e.val = 0 then 1 / 4 else 3 / 4) ∧
        selfLoopTailGrammar.AgreeWithinSizes (fun _ _ => 1 / 2) (selfLoopTailGrammar.chart γ m) 0 ∧
        ∀ x : ℝ, ∃ τ : selfLoopTailGrammar.Derivation 0,
          τ.prob (selfLoopTailGrammar.chart γ m) ≠
            τ.prob (selfLoopTailGrammar.sizeTiltRows (fun _ _ => 1 / 2) x) := by
  exact ⟨SelfLoopTailWitness.exactCount_eq, fun P _ hPpos _ γ m _ _ =>
      SelfLoopTailWitness.agreeWithinSizes_of_isPositiveLaw hPpos _, fun p q r t hp0 hp1 _ _ hr0 hr1
          _ _
      P hP0 hP1 γ m _ _ hQ0 hQ1 τ => SelfLoopTailWitness.prob_eq_factor_mul hp0 hp1 hr0 hr1 P _ hP0
          hP1
      hQ0 hQ1 τ, SelfLoopTailWitness.exists_isShareVector_chart_split⟩

/-- **E-V-25(e), second witness** (V.25(e)). On `s → ⟨A⟩ | ⟨B⟩`,
`A → ⟨A'⟩ | a`, `A' → ⟨A⟩`, `B → ⟨B'⟩ | ⟨D⟩`, `B' → ⟨B⟩`, `D → d`: the sizes through `A` are
even and through `B` odd, and the two cyclic components carry independent rates.

Reading: the skeleton is `parityComponentGrammar` (`s = 0`, `A = 1`, `A' = 2`, `B = 3`, `B' = 4`,
`D = 5`; production `0` of `A` is `⟨A'⟩`, production `0` of `B` is `⟨B'⟩`); "the sizes through `A`"
are the occupied sizes of `A` from `s` (`Skeleton.occupiedSizes`); the grammar has one derivation at
every size `n ≥ 2` and none below, so every pricing is a member of the family of every base; "the
two cyclic components carry independent rates" is: at a base with rows `r_A`, `r_B` on the stay
productions of `A` and `B`, the pricing whose output has `t`, `v` there has the return rate
`√(t/r_A)` at `A` and `√(v/r_B)` at `B` (each cyclic component has context size `2`), for every `t`,
`v`; and the two rates are independent: at every positive charge and every pair `t, v ∈ (0, 1)` some
share vector prices the stay rows to `t` at `A` and `v` at `B` (as
`witness_selfLoopTailGrammar_chart_ne_sizeTiltRows` states its pricing); this is the last conjunct.

Kept, though the proof does not read it: that `P` is a base, and `γ` and `m` a charge and a share
vector. The clause on return rates speaks of a base and of a pricing agreeing with it, and the
witness shows that clause sharp at every one of them. -/
theorem witness_parityComponentGrammar_isReturnRate_components :
    parityComponentGrammar.occupiedSizes 0 1 ⊆ {n | Even n} ∧
    parityComponentGrammar.occupiedSizes 0 3 ⊆ {n | Odd n} ∧
    (∀ n : ℕ, DerivationSizeCount.exactCount parityComponentGrammar 0 n = if 2 ≤ n then 1 else 0) ∧
    (∀ P : parityComponentGrammar.ProdFun, parityComponentGrammar.IsProperLaw P →
      parityComponentGrammar.IsPositiveLaw P → parityComponentGrammar.IsSubcriticalLaw P →
      ∀ γ m : parityComponentGrammar.ProdFun, parityComponentGrammar.IsPositiveCharge γ →
        parityComponentGrammar.IsShareVector m →
          parityComponentGrammar.AgreeWithinSizes P (parityComponentGrammar.chart γ m) 0) ∧
    (∀ rA rB t v : ℝ, 0 < t → 0 < v →
      ∀ P : parityComponentGrammar.ProdFun, parityComponentGrammar.IsProperLaw P →
        parityComponentGrammar.IsPositiveLaw P → parityComponentGrammar.IsSubcriticalLaw P →
        (∀ e : parityComponentGrammar.Production 1, e.val = 0 → P 1 e = rA) →
        (∀ e : parityComponentGrammar.Production 3, e.val = 0 → P 3 e = rB) →
      ∀ γ m : parityComponentGrammar.ProdFun, parityComponentGrammar.IsPositiveCharge γ →
        parityComponentGrammar.IsShareVector m →
        (∀ e : parityComponentGrammar.Production 1, e.val = 0 → parityComponentGrammar.chart γ m 1 e
            = t)
            →
        (∀ e : parityComponentGrammar.Production 3, e.val = 0 → parityComponentGrammar.chart γ m 3 e
            = v)
            →
          IsReturnRate parityComponentGrammar P (parityComponentGrammar.chart γ m) 1
              (Real.sqrt (t / rA)) ∧
            IsReturnRate parityComponentGrammar P (parityComponentGrammar.chart γ m) 3
              (Real.sqrt (v / rB))) ∧
    ∀ γ : parityComponentGrammar.ProdFun, parityComponentGrammar.IsPositiveCharge γ →
      ∀ t v : ℝ, 0 < t → t < 1 → 0 < v → v < 1 →
        ∃ m : parityComponentGrammar.ProdFun, parityComponentGrammar.IsShareVector m ∧
          (∀ e : parityComponentGrammar.Production 1, e.val = 0 → parityComponentGrammar.chart γ m 1
              e
              = t) ∧
          (∀ e : parityComponentGrammar.Production 3, e.val = 0 →
            parityComponentGrammar.chart γ m 3 e = v) := by
  exact ⟨ParityComponentWitness.occupiedSizes_one_subset,
      ParityComponentWitness.occupiedSizes_three_subset,
      ParityComponentWitness.exactCount_eq, fun P _ hPpos _ γ m _ _ =>
      ParityComponentWitness.agreeWithinSizes_chart P hPpos γ m, fun _ _ _ _ ht hv _ hPp
          hPpos _
      hP1 hP3 _ _ hγ hm hQ1 hQ3 => ParityComponentWitness.isRatioReturnRate_components ht hv
          hPp hPpos
      hP1 hP3 hγ hm hQ1 hQ3, ParityComponentWitness.exists_isShareVector_chart_stays⟩

/-! #### The ramp — V.27, V.28, V.29 -/

/-- **E-V-D11, a base uniform within every size: the stage laws of the ramp** (V.D11, "(iii) a law
uniform within every size (the flat laws, I.29), under which every stage law of the ramp is uniform
within every size too"). Let the base law `P` on `Der(s)` give any two derivations of the same size
the same mass. Then every stage law of the ramp, and every stage law of the capped ramp, gives any
two derivations of the same size the same mass.

Reading: "uniform within every size" is stated on point masses, `|τ| = |τ′| → Q{τ} = Q{τ′}`, the
size being `DerivationLaw.nodeCount`; the stage law of the ramp is
`Ramp.stageLaws P nodeCount R δ η N j` and that of the capped ramp
`CappedRamp.stageLaws C P nodeCount R δ η N j` (the two sweeps), each at every repeat measure `R`,
every `δ`, `η`, every `N`, every stage `j` and, for the capped ramp, every cap `C`.
Widened: the base law is any probability law on `Der(s)` uniform within every size; it need not be
the law of a base; no admissibility of `G` is assumed. -/
theorem rampStageLaws_sizeUniform {V : Type} [Fintype V] (G : Skeleton V) (s : V)
    (P : ProbabilityMeasure (G.Derivation s))
    (hP : ∀ τ τ' : G.Derivation s, DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
      (P : Measure (G.Derivation s)) {τ} = (P : Measure (G.Derivation s)) {τ'}) :
    (∀ (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ)
      (τ τ' : G.Derivation s), DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
      (Ramp.stageLaws P DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) {τ} =
        (Ramp.stageLaws P DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) {τ'}) ∧
    ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s)) (R : RepeatMeasure (G.Derivation s))
      (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) (τ τ' : G.Derivation s),
      DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
      (CappedRamp.stageLaws C P DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
          {τ} =
        (CappedRamp.stageLaws C P DerivationLaw.nodeCount R δ η N j :
          Measure (G.Derivation s)) {τ'} := by
  exact PricedGrammars.Skeleton.rampStageLaws_sizeUniform G s P hP

/-- **E-V-D11, witness: a forced law of Laps need not be uniform within every size** (V.D11,
"Laps' forced laws need not be"). On `A → ⟨A⟩⟨A⟩ | ε`, every proper, strictly positive,
subcritical law `Q` gives any two derivations of the same size the same mass, and the forced law of
`Q` in one setting of Laps (minimum `3` and width `1` on the one cyclic component, switch off) does
not.

Reading: the skeleton is `BranchingDivergence.treeSkeleton` on the one rule `()`; a safe law is
`IsProperLaw`, `IsPositiveLaw` and `IsSubcriticalLaw`; its derivation law is
`derivationMeasure Q hQ ()`; the setting is `LapsForcedSizeUniformWitness.setting` and its forced
law `DecoratedSkeleton.forcedLaw` (V.D20); "uniform within every size" is stated on point masses,
the size being `DerivationLaw.nodeCount`. The statement exhibits one setting and does not say which
setting Laps' search selects: it shows that a forced law of Laps need not be uniform within every
size. The library exhibits two derivations of size `7`, one of forced mass `0` and one of positive
forced mass (`LapsForcedSizeUniformWitness.witness_forcedLaw_not_sizeUniform`). -/
theorem witness_treeSkeleton_forcedLaw_not_sizeUniform
    {Q : BranchingDivergence.treeSkeleton.ProdFun}
    (hQ : BranchingDivergence.treeSkeleton.IsProperLaw Q)
    (hpos : BranchingDivergence.treeSkeleton.IsPositiveLaw Q)
    (hsub : BranchingDivergence.treeSkeleton.IsSubcriticalLaw Q) :
    (∀ τ τ' : BranchingDivergence.treeSkeleton.Derivation (),
      DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
      BranchingDivergence.treeSkeleton.derivationMeasure Q hQ () {τ} =
        BranchingDivergence.treeSkeleton.derivationMeasure Q hQ () {τ'}) ∧
    ¬ ∀ τ τ' : BranchingDivergence.treeSkeleton.Derivation (),
      DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
      LapsForcedSizeUniformWitness.setting.forcedLaw Q hQ () {τ} =
        LapsForcedSizeUniformWitness.setting.forcedLaw Q hQ () {τ'} := by
  exact ⟨(LapsForcedSizeUniformWitness.witness_forcedLaw_not_sizeUniform hQ hpos hsub).1,
    (LapsForcedSizeUniformWitness.witness_forcedLaw_not_sizeUniform hQ hpos hsub).2.2.2.2⟩

/-- **E-V-27(a)** (V.27(a), with V.D13(b), V.D14, V.D16). For every base law `P`
(any probability law on `Der(s)`), repeat measure, stage, history, strength `λ ≥ 0` and
`𝒥 ∈ ℕ ∪ {∞}`: `Q ↦ ℛ_d(N; Q)` is convex on `F_𝒥(P)` (each `ℛ_τ(Q(τ))` is convex in `Q(τ)`, which is
affine in the size law, V.D13(b)) and `Q ↦ KL(Q ‖ P)` is strictly convex, so `ℒ_λ` has at most one
minimiser on `F_𝒥(P)`; one exists — a size law solving the stationarity form of (b) exists, its
factors `exp(−λ ς_n)` lying in `[e^{−λ Λ_ℛ}, 1]` and its normaliser in `[e^{−λ Λ_ℛ}, 1]` (the
stationary construction), and by convexity it is the minimiser; it charges every size — so
`Q_{λ,𝒥}` is well defined.

Reading: the base law is any probability measure `Pm` on `Der(s)` (the base law of the section
conventions among them); clock, stage, history as in the section conventions; the repeat measure is
any `R : RepeatMeasure` on `Der(s)` (V.D13(b)); `F_𝒥(P)` is `IsMember` over
`truncatedSize nodeCount J`, `J : ℕ∞` (`⊤` is `∞`); convexity is along the mixtures
`a • Q₁ + (1 − a) • Q₂`, `a ∈ [0, 1]`, of two members, with `ℛ_d(N; Q)` the measure's per-draw
reading `R.perDraw hist Q nj` in `[0, ∞]`; strict convexity of the relative entropy
(`discreteRelEntropy`, in `[0, ∞]`) is read on its effective domain, at two distinct members of
finite relative entropy and `a ∈ (0, 1)`; "`ℒ_λ` has exactly one minimiser on `F_𝒥(P)`" is `∃!` of
`Ramp.IsMinimizer` (a member, charging every size, with least `KL + λ·ℛ_d` among members), and
"`Q_{λ,𝒥}` is well defined" is: the chosen `Ramp.truncatedProjection` is that minimiser. The
stationary construction (the size law solving (b)) is the route to existence; its normaliser bracket
is the last conjunct: one `Z ∈ [e^{−λΛ_ℛ}, 1]` (`Λ_ℛ` the measure's `R.bound hist nj`) with every
class mass of `Q_{λ,𝒥}` equal to `p_c·exp(−λ ς_c(Q_{λ,𝒥}))/Z` (`ς_c` the library `Ramp.staleness`),
at every `𝒥 ∈ ℕ ∪ {∞}`. The factor bracket `e^{−λς_c} ∈ [e^{−λΛ_ℛ}, 1]` is the repeat measure's
`bound` field and is not restated; the density bound it gives the ramp,
`Q_{λ,𝒥}(τ)/P(τ) ≤ e^{λ Λ_ℛ}`, is stated where it is read
(`lawStageExponent_stageLaws_le_maxDensityRatio`, `sizeCap_frontierCertificate`).

Widened: `hG`, `hpre`, `hPpos`, `hPsub` and `hPm` (productivity,
preconditioning, and the base's positivity, subcriticality and identification with
rows `P`; with them the rows `P` and their properness `hPp`) and the `[DecidableEq V]` instance are
not read. -/
theorem stageProjection_convex_existsUnique {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ∞) :
    (∀ Q₁ Q₂ : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q₁ →
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q₂ →
      ∀ a : ℝ≥0, a ≤ 1 →
        R.perDraw hist (a • Q₁ + (1 - a) • Q₂) nj ≤
          (a : ℝ≥0∞) * R.perDraw hist Q₁ nj +
            ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw hist Q₂ nj) ∧
    (∀ Q₁ Q₂ : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q₁ →
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q₂ →
      Q₁ ≠ Q₂ →
      InformationTheory.discreteRelEntropy Q₁ (Pm : Measure (G.Derivation s)) ≠ ⊤ →
      InformationTheory.discreteRelEntropy Q₂ (Pm : Measure (G.Derivation s)) ≠ ⊤ →
      ∀ a : ℝ≥0, 0 < a → a < 1 →
        InformationTheory.discreteRelEntropy (a • Q₁ + (1 - a) • Q₂)
            (Pm : Measure (G.Derivation s)) <
          (a : ℝ≥0∞) *
              InformationTheory.discreteRelEntropy Q₁ (Pm : Measure (G.Derivation s)) +
            ((1 - a : ℝ≥0) : ℝ≥0∞) *
              InformationTheory.discreteRelEntropy Q₂ (Pm : Measure (G.Derivation s))) ∧
    (∃! Q : Measure (G.Derivation s),
      Ramp.IsMinimizer (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist nj lam Q) ∧
    Ramp.IsMinimizer (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist nj lam
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) ∧
    ∃ Z : ℝ, Real.exp (-((lam : ℝ) * R.bound hist nj)) ≤ Z ∧ Z ≤ 1 ∧
      ∀ c : ℕ∞,
        ((Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
            Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c})).toReal =
        ((Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c})).toReal *
          Real.exp (-((lam : ℝ) * (Ramp.staleness (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
              Measure (G.Derivation s)) nj c).toReal)) / Z := by
  exact ⟨(Ramp.stageProjection_convex_unique Pm DerivationLaw.nodeCount R hN hhist hnj lam J).1,
      (Ramp.stageProjection_convex_unique Pm DerivationLaw.nodeCount R hN hhist hnj lam J).2.1,
      (Ramp.stageProjection_convex_unique Pm DerivationLaw.nodeCount R hN hhist hnj lam J).2.2.1,
      (Ramp.stageProjection_convex_unique Pm DerivationLaw.nodeCount R hN hhist hnj lam J).2.2.2,
      Ramp.truncatedProjection_exists_normalizer_of_stage Pm DerivationLaw.nodeCount R hN hhist hnj
      lam J⟩

/-- **E-V-27(b)** (V.27(b), with V.D14). The stationarity certificate. For every
base law `P` (any probability law on `Der(s)`), repeat measure, stage, history, `λ ≥ 0` and
`𝒥 ∈ ℕ ∪ {∞}`: a size law `q` on the classes of `F_𝒥(P)` is the size law of `Q_{λ,𝒥}` iff
`q_n = p_n exp(−λ ς_n(q))/Z` for every class (V.D14; the saturated class with its averaged
staleness).

At `𝒥 < ∞` there are finitely many classes, so this is a finite system of equations: a proposed size
law is checked by evaluating `ℛ`, with no minimisation.
Reading: as `stageProjection_convex_existsUnique`; a member of `F_𝒥(P)` is determined by its size
law, so "the size law `q` is `Q_{λ,𝒥}`'s" is read on the member `Q`: `Q` is the minimiser
(`Ramp.IsMinimizer`, unique by E-V-27(a)); the stationarity form is the library
`Ramp.IsStationaryForm` over the classes `truncatedSize nodeCount J`: one `Z > 0` with `q_c =
p_c·exp(−λ ς_c(Q))/Z` on every class of positive base mass, `ς_c` the measure's staleness
`Ramp.staleness` (the base's within-class average of the gradient `ℛ′_τ(Q(τ))`) — at the saturated
class the `P`-average over the class.
Widened: `hG`, `hpre`, `hPpos`, `hPsub` and `hPm` (productivity,
preconditioning, and the base's positivity, subcriticality and identification with
rows `P`; with them the rows `P` and their properness `hPp`) and the `[DecidableEq V]` instance are
not read. -/
theorem stageProjection_isMinimizer_iff {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ∞) :
    ∀ Q : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q →
      (Ramp.IsMinimizer (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist nj lam Q ↔
        Ramp.IsStationaryForm (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist nj lam Q) := by
  exact Ramp.stageProjection_isMinimizer_iff Pm
    DerivationLaw.nodeCount R hN hhist hnj lam J

/-- **E-V-27(c)** (V.27(c)). For every base law `P` (any probability law on
`Der(s)`), repeat measure, stage, history and `𝒥 ∈ ℕ ∪ {∞}`: `Q_{0,𝒥} = P`; `λ ↦ KL(Q_{λ,𝒥} ‖ P)` is
nondecreasing and `λ ↦ ℛ_d(N; Q_{λ,𝒥})`, hence `ℛ(N; Q_{λ,𝒥}) = (n_j/N) ℛ_d`, nonincreasing on
`[0, ∞)` (the exchange inequality `(λ − λ')(ℛ_{d,λ} − ℛ_{d,λ'}) ≤ 0` from the two minimisations);
and all three are continuous in `λ`, at `𝒥 = ∞` too.

Reading: as `stageProjection_convex_existsUnique`; `Q_{λ,𝒥}` is `Ramp.truncatedProjection Pm
nodeCount J R hist nj λ` (the minimiser, E-V-27(a)); `λ` ranges over `ℝ≥0` (`[0, ∞)`); `ℛ_d` is the
per-draw reading `R.perDraw` in `[0, ∞]` and `ℛ(N; ·)` the reading `R.reading` in `ℝ` (the identity
`ℛ = (n_j/N) ℛ_d` is the definition of `ℛ_d`, V.D13(b), and is not restated; both monotonicities are
stated).

Widened: `hG`, `hpre`, `hPpos`, `hPsub` and `hPm` (productivity,
preconditioning, and the base's positivity, subcriticality and identification with
rows `P`; with them the rows `P` and their properness `hPp`) and the `[DecidableEq V]` instance are
not read. -/
theorem stageProjection_strength {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) (J : ℕ∞) :
    (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj 0 :
        Measure (G.Derivation s)) = Pm ∧
    Monotone (fun lam : ℝ≥0 => InformationTheory.discreteRelEntropy
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) (Pm : Measure (G.Derivation s))) ∧
    Antitone (fun lam : ℝ≥0 => R.perDraw hist
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) nj) ∧
    Antitone (fun lam : ℝ≥0 => R.reading hist
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) nj) ∧
    Continuous (fun lam : ℝ≥0 => InformationTheory.discreteRelEntropy
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) (Pm : Measure (G.Derivation s))) ∧
    Continuous (fun lam : ℝ≥0 => R.perDraw hist
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) nj) ∧
    Continuous (fun lam : ℝ≥0 => R.reading hist
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
        Measure (G.Derivation s)) nj) := by
  exact Ramp.stageProjection_strength Pm DerivationLaw.nodeCount R
    hN hhist hnj J

/-- **E-V-27(d)** (V.27(d), with V.D15). The constrained form. At `𝒥 < ∞`, for
every repeat measure, when the base meets the budget or some member of `F_𝒥(P)` has
`ℛ(N; Q) < δ`, the least strength `λ*` with `ℛ(N; Q_{λ*,𝒥}) ≤ δ` exists, `Q_{λ*,𝒥}` is the member
of `F_𝒥(P)` of least relative entropy from the base among those meeting the budget (the
constrained optimum), and `λ* = 0` iff the base meets the budget.

Reading: as `stageProjection_convex_existsUnique`, at `J : ℕ`; the budget `δ` is any real (V.D15's
`δ ∈ (0, 1)` among them); "`Q` meets the budget" is
`R.reading hist Q nj ≤ δ` (`ℛ(N; Q) ≤ δ`), "the base meets the budget" the same at `Q = P`; the
least strength is the library `Ramp.leastStrength` (an infimum in `[0, ∞]`), and "it
exists" is: it is finite and its real value is the least element of
`{λ : ℛ(N; Q_{λ,𝒥}) ≤ δ}`; `Q_{λ*,𝒥}` is the truncated projection at that value (bound as `Qstar`
by `hQstar`); "the member of least relative entropy among those meeting the budget" is:
`Q_{λ*,𝒥}` is a member meeting the budget, no member meeting the budget has smaller relative
entropy, and every member meeting the budget with the same relative entropy is `Q_{λ*,𝒥}`.

Widened: `hG`, `hpre`, `hPpos`, `hPsub`, `hPm`, `hδ` and `hδ1`
(productivity, preconditioning, the base's positivity, subcriticality and
identification with rows `P`, and `0 < δ < 1`; with them the rows `P` and their properness `hPp`)
and the `[DecidableEq V]` instance are not read. -/
theorem stageProjection_budget {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (J : ℕ) (δ : ℝ)
    (hatt : R.reading hist (Pm : Measure (G.Derivation s)) nj ≤ δ ∨
      ∃ Q : Measure (G.Derivation s),
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q ∧
        R.reading hist Q nj < δ)
    (Qstar : Measure (G.Derivation s))
    (hQstar : Qstar = (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj
      (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal :
        Measure (G.Derivation s))) :
    Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ ≠ ⊤ ∧
    IsLeast {lam : ℝ≥0 | R.reading hist
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) nj ≤ δ}
      (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal ∧
    ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Qstar ∧
    R.reading hist Qstar nj ≤ δ ∧
    (∀ Q : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q →
      R.reading hist Q nj ≤ δ →
        InformationTheory.discreteRelEntropy Qstar (Pm : Measure (G.Derivation s)) ≤
          InformationTheory.discreteRelEntropy Q (Pm : Measure (G.Derivation s)) ∧
        (InformationTheory.discreteRelEntropy Q (Pm : Measure (G.Derivation s)) =
            InformationTheory.discreteRelEntropy Qstar (Pm : Measure (G.Derivation s)) →
          Q = Qstar)) ∧
    (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ = 0 ↔
      R.reading hist (Pm : Measure (G.Derivation s)) nj ≤ δ) := by
  exact Ramp.stageProjection_budget Pm DerivationLaw.nodeCount
    R hN hhist hnj J hatt hQstar

/-- **E-V-28(a)** (V.28(a), with V.D13(b)). For every base, repeat measure,
stage and history, with `h := N_j ℛ(N_j)` the history's reading (`h := 0` at stage `0`; at the
exact measure the expected repeats of the history): `ℛ(N; Q) ≥ h/N` for every law `Q` of stage `j`
(the stage part is nonnegative, (M6)); if a cyclic component is reachable from `s`,
`inf_{Q ∈ F(P)} ℛ(N; Q) = h/N` and `inf_{Q ∈ F_𝒥(P)} ℛ(N; Q) → h/N` as `𝒥 → ∞`.

Reading: base, stage, history as in the section conventions, at any checkpoints `N` (neither slack
nor preconditioning is assumed); the repeat measure is any `R : RepeatMeasure` on `Der(s)`;
`N = N (j + 1)` (the history's draws plus the stage's); `h` is the history's run total
`R.total hist` (`N·ℛ` of the earlier stages' draws, `0` for the empty history of stage `0` by (M6));
at a slack clock the history has `N_j` draws, so `h = N_j ℛ(N_j)`; "every law `Q` of stage `j`" is
every probability law on `Der(s)`; the infimum over `F(P)` is the greatest lower bound (`IsGLB`) of
the readings `R.reading hist Q nj` of the members over `truncatedSize nodeCount ⊤`; the infimum over
`F_𝒥(P)`, `J : ℕ`, is `sInf` of the same set at `J` (nonempty, bounded below by the first clause).
-/
theorem reading_floor_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) :
    (∀ Q : ProbabilityMeasure (G.Derivation s),
      R.total hist / (N (j + 1) : ℝ) ≤
        R.reading hist (Q : Measure (G.Derivation s)) nj) ∧
    (¬ Condensation.IsAcyclicBelow G s →
      IsGLB ((fun Q => R.reading hist Q nj) ''
          {Q | ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q})
        (R.total hist / (N (j + 1) : ℝ)) ∧
      Tendsto (fun J : ℕ => sInf ((fun Q => R.reading hist Q nj) ''
          {Q | ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q}))
        atTop (𝓝 (R.total hist / (N (j + 1) : ℝ)))) := by
  exact Skeleton.reading_floor_of_derivations hG hPp hPpos hPsub Pm hPm R law j hist hhist nj
    hnj

/-- **E-V-28(b)** (V.28(b)). Along the sweep, at every repeat measure. If every
earlier stage met the budget, `h ≤ δ N_j < δ N`; so, with a cyclic component reachable from `s`,
the budget is strictly attainable in `F(P)` and strictly attainable in `F_𝒥(P)` for every `𝒥`
large enough, at every stage, by induction from stage `0`.

Reading: base, clock, stage, history as in the section conventions; the repeat measure is any
`R : RepeatMeasure` on `Der(s)`; `h` is the history's run total `R.total hist`; the
budget `δ > 0`; "every earlier stage met the budget" is: the run with the laws `law` reads at
most `δ` through the end `N (i + 1)` of every stage `i < j` (`R.runReading` of
`StageClock.runDrawFamily`, the run's `ℛ(N_{i+1})`; at a slack clock it is the reading stage
`i`'s law is chosen by, `Ramp.reading_earlierStages_eq_runReading`); `N_j` is the
history's draw count `hist.drawCount`; "strictly attainable in `F_𝒥(P)`" is: some member over
`truncatedSize nodeCount J` has `ℛ(N; Q) < δ`, and "for every `𝒥` large enough" is
`∀ᶠ J in atTop`. "At every stage, by induction from stage `0`" is the second conjunct, read on
the sweep itself — the stage laws `CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` at
any tolerance `η > 0`: every stage meets the budget and the budget is strictly attainable at every
stage.

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1`
are not read. -/
theorem ratioCap_budget_sweep_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (δ : ℝ) (hδ : 0 < δ) :
    ((∀ i < j, R.runReading (StageClock.runDrawFamily N law (N (i + 1))) ≤ δ) →
      R.total hist ≤ δ * hist.drawCount ∧
      R.total hist < δ * N (j + 1) ∧
      (¬ Condensation.IsAcyclicBelow G s →
        (∃ Q : Measure (G.Derivation s),
          ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q ∧
          R.reading hist Q nj < δ) ∧
        ∀ᶠ J : ℕ in atTop, ∃ Q : Measure (G.Derivation s),
          ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q ∧
          R.reading hist Q nj < δ)) ∧
    ∀ η : ℝ, 0 < η → ¬ Condensation.IsAcyclicBelow G s → ∀ i : ℕ,
      R.runReading (StageClock.runDrawFamily N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N) (N (i + 1))) ≤ δ ∧
      (∃ Q : Measure (G.Derivation s),
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q ∧
        R.reading (StageClock.earlierStages N
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N) i) Q
          (StageClock.stageDrawCount N (N (i + 1)) i) < δ) ∧
      ∀ᶠ J : ℕ in atTop, ∃ Q : Measure (G.Derivation s),
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q ∧
        R.reading (StageClock.earlierStages N
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N) i) Q
          (StageClock.stageDrawCount N (N (i + 1)) i) < δ := by
  exact Skeleton.ratioCap_budget_sweep_of_derivations hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hN law j hist hhist nj hnj hδ

/-- **E-V-28(c)** (V.28(c), with V.D15). The acyclic case. For every base,
repeat measure, stage and history: if no cyclic component is reachable, `Der(s)` is finite and
`ℛ(N; Q) ≥ rep(N; Q) ≥ 1 − |Der(s)|/N` for every law `Q` of stage `j`; the fallback of V.D15 exists
and is unique (least `ℛ` over the compact closure, a convex set of minimisers, then the strictly
convex relative entropy), and it is the limit of `Q_{λ,𝒥}` as `λ → ∞` at every `𝒥` above the
largest length.

Reading: base, clock, stage, history as in the section conventions; the repeat measure is any
`R : RepeatMeasure` on `Der(s)`; "no cyclic component is reachable" is
`Condensation.IsAcyclicBelow G s`; `|Der(s)|` is `Nat.card (G.Derivation s)`; "every law `Q` of
stage `j`" is every probability law on `Der(s)`; `rep(N; Q)` is the expected repeat fraction
`(hist.extend Q nj).repeatFraction` and `ℛ(N; Q)` the reading `R.reading hist Q nj`; the fallback
is the library least-reading projection onto the closure of `F(P)` over the sizes
(`Ramp.IsLeastReadingProjection`, `leastReadingProjection` over `nodeCount`, as
`Ramp.stageLawStep` uses it), "exists and is unique" is `∃!` of its property; "`𝒥` above
the largest length" is: every derivation from `s` has length `< 𝒥`; the limit as `λ → ∞` is read on
the point masses (a finite set of derivations).

Widened: productivity `hG` and preconditioning `hpre` are not
read. -/
theorem acyclic_leastReadingProjection_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) :
    Condensation.IsAcyclicBelow G s →
      Finite (G.Derivation s) ∧
      (∀ Q : ProbabilityMeasure (G.Derivation s),
        1 - (Nat.card (G.Derivation s) : ℝ) / N (j + 1) ≤
            (hist.extend (Q : Measure (G.Derivation s)) nj).repeatFraction ∧
          (hist.extend (Q : Measure (G.Derivation s)) nj).repeatFraction ≤
            R.reading hist (Q : Measure (G.Derivation s)) nj) ∧
      (∃! Q : Measure (G.Derivation s),
        Ramp.IsLeastReadingProjection (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount R hist nj Q) ∧
      ∀ J : ℕ, (∀ τ : G.Derivation s, DerivationLaw.nodeCount τ < J) →
        ∀ τ : G.Derivation s,
          Tendsto (fun lam : ℝ≥0 =>
              (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
                Measure (G.Derivation s)) {τ}) atTop
            (𝓝 ((Ramp.leastReadingProjection Pm DerivationLaw.nodeCount R hist nj :
              Measure (G.Derivation s)) {τ})) := by
  exact Skeleton.acyclic_leastReadingProjection_of_derivations hPp hPpos hPsub
    Pm hPm R hN law j hist hhist nj hnj

open Ramp DerivationLaw RampBaseUniformWitness OneRuleTwoTerminalsWitness OneSizeStageWitness in
/-- **E-V-28(c), witness: the fallback is least over the family only** (V.28(c), with V.D15). On
`S → a | b`, admissible at every positive charge, with no cyclic component, at the base law
`(9/10, 1/10)`, proper, strictly positive and subcritical: the closure of the family is the base
alone, and at a first stage of two or more draws the base is the law of least exact repeat measure
in it, while the law `(1/2, 1/2)` has a strictly smaller one.

Reading: the skeleton is `twoWordSkeleton`, the base `skewBase`, the law `(1/2, 1/2)` `evenBase`;
the exact repeat measure is `Ramp.exactMeasure`, its reading the expected repeat fraction; the
family is read over the sizes (`nodeCount`). -/
theorem witness_skewBase_reading_lt_leastReadingProjection :
    (∀ γ : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
      twoWordSkeleton.IsAdmissibleGrammar () γ) ∧
    Condensation.IsAcyclicBelow twoWordSkeleton () ∧
    twoWordSkeleton.IsProperLaw skewLaw ∧ twoWordSkeleton.IsPositiveLaw skewLaw ∧
    twoWordSkeleton.IsSubcriticalLaw skewLaw ∧
    (∀ Q : Measure (twoWordSkeleton.Derivation ()),
      ClassInvariantLaw.IsClosureMember
        (skewBase : Measure (twoWordSkeleton.Derivation ())) nodeCount Q ↔ Q = skewBase) ∧
    ∀ (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure (twoWordSkeleton.Derivation ())) (m : ℕ),
      2 ≤ m →
        leastReadingProjection skewBase nodeCount exactMeasure
            (StageClock.earlierStages N law 0) m = skewBase ∧
          (exactMeasure (T := twoWordSkeleton.Derivation ())).reading
              (StageClock.earlierStages N law 0)
              (evenBase : Measure (twoWordSkeleton.Derivation ())) m <
            (exactMeasure (T := twoWordSkeleton.Derivation ())).reading
              (StageClock.earlierStages N law 0)
              (leastReadingProjection skewBase nodeCount exactMeasure
                (StageClock.earlierStages N law 0) m :
                  Measure (twoWordSkeleton.Derivation ())) m := by
  exact ⟨fun _ hγ =>
      ⟨fun _ => CountFlow.UsedReaches.refl, twoWordSkeleton_productive, hγ.isActiveCharge ()⟩,
    OneSizeStageWitness.isAcyclicBelow, skewLaw_isProperLaw, skewLaw_isPositiveLaw,
    skewLaw_isSubcriticalLaw,
    fun Q => isClosureMember_iff skewBase
      (fun τ τ' => (nodeCount_eq_one τ).trans (nodeCount_eq_one τ').symm) Q,
    fun N law _ hm => reading_evenBase_lt_leastReadingProjection N law hm⟩

/-- **E-V-28(d)** (V.28(d), with V.D16, V.29). The frontier exists. For every
base, repeat measure, stage and history: when the budget is strictly attainable in `F(P)` and every
history law has a finite largest density ratio against the base (every stage law along the sweep
does: at most `e^{λ_i Λ_ℛ^{(i)}}`), `λ_j(𝒥)` is bounded in `𝒥` and
`gap_𝒥(λ_j(𝒥), ς^c_𝒥(λ_j(𝒥))) → 0` as `𝒥 → ∞` (V.29), so some `𝒥` qualifies in V.D16.

Reading: base, clock, stage, history as in the section conventions; the repeat measure is any
`R : RepeatMeasure` on `Der(s)`; the budget `δ` is any real, the tolerance `η > 0`;
"strictly attainable in `F(P)`" is: some member over `truncatedSize nodeCount ⊤` has
`ℛ(N; Q) < δ` (`hstrict`); "every history law has a finite largest density ratio" is `hK`, with
`e^{D_∞(μ‖P)} = sup_τ μ(τ)/P(τ)` the library `RepeatPenalty.maxDensityRatio`; `λ_j(𝒥)` is
`Ramp.leastStrength Pm nodeCount J R hist nj δ` (in `[0, ∞]`), "bounded in `𝒥`" is
eventually bounded by a finite `B`; `ς^c_𝒥(λ)` is the sharp certificate
`CappedRamp.sharpTailBound RatioCap.size` (in `[0, ∞]`; eventually finite) and `gap_𝒥` is
`CappedRamp.stageGap RatioCap.size`, read through `toReal`; "some `𝒥` qualifies" is
`∃ J, CappedRamp.IsQualifyingLevel RatioCap.size Pm nodeCount R δ η hist nj J` (the
qualification at the sharp certificate).

Widened: productivity `hG`, preconditioning `hpre` and the
bounds `hδ : 0 < δ`, `hδ1 : δ < 1` are not read. -/
theorem ratioCap_frontier_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) (δ : ℝ)
    (η : ℝ) (hη : 0 < η)
    (hK : ∀ i : Fin j,
      RepeatPenalty.maxDensityRatio (hist.law i) (Pm : Measure (G.Derivation s)) ≠ ⊤)
    (hstrict : ∃ Q : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q ∧
      R.reading hist Q nj < δ) :
    (∃ B : ℝ≥0, ∀ᶠ J : ℕ in atTop,
      Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ ≤ B) ∧
    (∀ᶠ J : ℕ in atTop,
      CappedRamp.sharpTailBound CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R hist nj
        (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal J ≠
          ⊤) ∧
    Tendsto (fun J : ℕ => CappedRamp.stageGap CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R hist nj
        (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal J
        (CappedRamp.sharpTailBound CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R hist nj
          (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal
          J).toReal)
      atTop (𝓝 0) ∧
    ∃ J : ℕ, CappedRamp.IsQualifyingLevel CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R δ η hist nj J := by
  exact Skeleton.ratioCap_frontier_of_derivations hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hN law j hist hhist nj hnj δ hη hK hstrict

/-- **E-V-29(a), the three-point identity** (V.29(a)). For every member `Q′` of the
family, `ℒ_λ(Q′) − ℒ_λ(Q_λ) = KL(Q′ ‖ Q_λ) + λ B`, with the bracket
`B = ℛ_d(N; Q′) − ℛ_d(N; Q_λ) − Σ_τ ℛ′_τ(Q_λ(τ))(Q′(τ) − Q_λ(τ))` nonnegative.

Reading: `Q_λ` is `Ramp.truncatedProjection Pm nodeCount J R hist m λ`, the ramp truncated at `J`,
and `Q′` a member of `F_J(Pm)`; the clause's untruncated ramp and family are `J = ⊤`. The bracket is
`R.bregman hist m Q_λ Q′`; `ℒ_λ` is `Ramp.lagrangian`, in `[0, ∞]`, so the identity is written with
`ℒ_λ(Q_λ)` on the right. The history is any family of probability laws and the stage draws `m ≥ 1`
times.

Widened: stated for every probability law `Pm` on `Der(s)`, at every level `J`, and at every history
of probability laws, the stages before one of a sweep or not. -/
theorem lagrangian_eq_add_bregman {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s)) (R : RepeatMeasure (G.Derivation s)) {ι : Type*}
    (hist : Occupancy.DrawFamily (G.Derivation s) ι)
    (hhist : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k)) (m : ℕ) (hm : 1 ≤ m)
    (lam : ℝ≥0) (J : ℕ∞) (Q' : ProbabilityMeasure (G.Derivation s))
    (hQ' : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
      (Q' : Measure (G.Derivation s))) :
    Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist m lam Q' =
        InformationTheory.discreteRelEntropy (Q' : Measure (G.Derivation s))
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist m lam) +
          Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist m lam
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist m lam) +
          ENNReal.ofReal (lam * R.bregman hist m
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist m lam) Q') ∧
      0 ≤ R.bregman hist m
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist m lam) Q' := by
  exact ⟨(Ramp.isMinimizer_truncatedProjection Pm R DerivationLaw.nodeCount J hhist hm
    lam).lagrangian_eq_add_bregman hhist hm hQ', R.bregman_nonneg hhist m _ _⟩

/-- **E-V-29(a)** (V.29(a), with V.D16). For every base, repeat measure, stage, history, `λ ≥ 0` and
`𝒥 ∈ ℕ`, with `ς_{≥𝒥} := sup_{n ≥ 𝒥} ς_n(Q_λ)` the tail staleness of the untruncated ramp and
`gap_𝒥` the truncation gap (V.D16): freezing the ramp's factor from `𝒥` on (`f_n := f_{𝒥′}` for `n ≥
𝒥`, `𝒥′` the least attainable size `≥ 𝒥`) gives a member `Q_λ^{→𝒥}` of `F_𝒥(P)` with `e^{−2λ ς_{≥𝒥}}
≤ Q_λ^{→𝒥}(τ)/Q_λ(τ) ≤ e^{2λ ς_{≥𝒥}}` for every `τ`, and `ℒ_λ(Q_λ^{→𝒥}) − ℒ_λ(Q_λ) ≤ gap_𝒥(λ,
ς_{≥𝒥})`.

The route — the three-point identity `ℒ_λ(Q′) − ℒ_λ(Q_λ) = KL(Q′ ‖ Q_λ) + λ [ℛ_d(N; Q′) − ℛ_d(N;
Q_λ) − Σ_τ ℛ′_τ(Q_λ(τ))(Q′(τ) − Q_λ(τ))]` for every `Q′ ∈ F(P)`, the relative entropy at most
`2λ ς_{≥𝒥}`, and the bracket at most `2Λ_ℛ(e^{2λ ς_{≥𝒥}} − 1)` (gradient bound) and at most
`curv_𝒥(λ)(e^{2λ ς_{≥𝒥}} − 1)²` (curvature (M5), with `Q_λ ≤ κ^cap_𝒥(λ) P`) — is the proof of the
bound; the identity is `lagrangian_eq_add_bregman`.
Reading: base, clock, stage, history as in the section conventions; the repeat measure is any
`R : RepeatMeasure` on `Der(s)`; the untruncated ramp `Q_λ` is
`Ramp.truncatedProjection Pm nodeCount ⊤ R hist nj λ` (bound as `Qlam`); `ς_n(Q_λ)` is
`Ramp.staleness` at the size class `n` (class map `nodeCount`) with `Q_λ` as the
candidate, and `ς_{≥𝒥}` its supremum over `n ≥ 𝒥` in `[0, ∞]` (bound as `sJ`, read through `toReal`;
it is at most the gradient bound); "the ramp's factor" is any strictly positive factor `f` of
finite normaliser with `Q_λ = factorLaw Pm nodeCount f` (the frozen law does not depend on which:
factors of one member agree up to scale on the attainable sizes); `𝒥′` is the least attainable
length `≥ 𝒥` (`attainableSizes s`, the sizes of positive base mass); the ratio bounds are read
multiplicatively on point masses; `ℒ_λ` is `Ramp.lagrangian` (in `[0, ∞]`), the
difference read as `ℒ_λ(Q_λ^{→𝒥}) ≤ ℒ_λ(Q_λ) + gap_𝒥(λ, ς_{≥𝒥})`; `gap_𝒥` is
`CappedRamp.stageGap RatioCap.size` (the minimum of the gradient-bound arm and the curvature
arm, V.D16).

Widened: productivity `hG`, preconditioning `hpre` and the
frontier bound `hJ : 1 ≤ J` are not read. -/
theorem freeze_theory_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ) (Qlam : ProbabilityMeasure (G.Derivation s))
    (hQlam : Qlam =
      Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam)
    (sJ : ℝ≥0∞)
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount R hist
      (Qlam : Measure (G.Derivation s)) nj n) :
    ∀ f : ℕ → ℝ≥0, (∀ n, 0 < f n) →
      ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount f ≠ ⊤ →
      (Qlam : Measure (G.Derivation s)) =
        ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount f →
      ∀ Qfr : Measure (G.Derivation s),
        Qfr = ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount
          (fun n => if n < J then f n else f (sInf {n' | J ≤ n' ∧ n' ∈ G.attainableSizes s})) →
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Qfr ∧
        (∀ τ : G.Derivation s,
          ENNReal.ofReal (Real.exp (-(2 * lam * sJ.toReal))) *
              (Qlam : Measure (G.Derivation s)) {τ} ≤ Qfr {τ} ∧
            Qfr {τ} ≤
              ENNReal.ofReal (Real.exp (2 * lam * sJ.toReal)) *
                (Qlam : Measure (G.Derivation s)) {τ}) ∧
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam Qfr ≤
          Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
              (Qlam : Measure (G.Derivation s)) +
            ENNReal.ofReal (CappedRamp.stageGap CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R hist nj lam J
              sJ.toReal) := by
  exact CappedRamp.freeze_theory_of_derivations G CappedRamp.RatioCap.size
    hPp hPpos hPsub hPm R hN hhist hnj lam J hQlam hsJ

/-- **E-V-29(b)** (V.29(b)). For every base, repeat measure, stage, history,
`λ ≥ 0` and `𝒥 ∈ ℕ`: `KL(Q_{λ,𝒥} ‖ Q_λ) ≤ ℒ_λ(Q_{λ,𝒥}) − ℒ_λ(Q_λ) ≤ gap_𝒥(λ, ς_{≥𝒥})` (the minimiser
of a relative entropy plus a convex function lies below every other member of the convex family by
at least their relative entropy), hence `‖Q_{λ,𝒥} − Q_λ‖_TV ≤ (gap_𝒥(λ, ς_{≥𝒥})/2)^{1/2}`.

Reading: as `freeze_theory_of_derivations`; `Q_{λ,𝒥}` is
`Ramp.truncatedProjection Pm nodeCount J R hist nj λ`; the differences are read additively in
`[0, ∞]`: `KL(Q_{λ,𝒥} ‖ Q_λ) + ℒ_λ(Q_λ) ≤ ℒ_λ(Q_{λ,𝒥}) ≤ ℒ_λ(Q_λ) + gap_𝒥(λ, ς_{≥𝒥})`; the total
variation distance is `sup_A |Q_{λ,𝒥}(A) − Q_λ(A)|` over the events `A ⊆ Der(s)`. The parenthesis
gives the reason and is not part of the theorem.

Widened: productivity `hG`, preconditioning `hpre` and the
frontier bound `hJ : 1 ≤ J` are not read. -/
theorem truncatedProjection_gap_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ) (Qlam : ProbabilityMeasure (G.Derivation s))
    (hQlam : Qlam =
      Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam)
    (sJ : ℝ≥0∞)
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount R hist
      (Qlam : Measure (G.Derivation s)) nj n) :
    InformationTheory.discreteRelEntropy
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) (Qlam : Measure (G.Derivation s)) +
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Qlam : Measure (G.Derivation s)) ≤
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) ∧
    Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) ≤
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Qlam : Measure (G.Derivation s)) +
        ENNReal.ofReal (CappedRamp.stageGap CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R hist nj lam J
          sJ.toReal) ∧
    ∀ A : Set (G.Derivation s),
      |((Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) A).toReal -
          ((Qlam : Measure (G.Derivation s)) A).toReal| ≤
        Real.sqrt (CappedRamp.stageGap CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R hist nj lam J
          sJ.toReal / 2) := by
  exact CappedRamp.truncatedProjection_gap_of_derivations G
    CappedRamp.RatioCap.size hPp hPpos hPsub hPm R hN hhist hnj lam J hQlam hsJ

/-- **E-V-29(c)** (V.29(c), with V.D13(b), V.D16). The certificate. For every
base, repeat measure, stage, history, `λ ≥ 0` and `𝒥 ∈ ℕ`: for `n ≥ 𝒥`,
`ς_n ≤ (N − 1)·K·P̄_n ≤ (N − 1)·K·S_n(2)^{1/2}` (the union ceiling; `P̄_n ≤ S_n(2)^{1/2}`), `K` any
bound on `μ(τ)/P(τ)` over `|τ| ≥ 𝒥` and the run's laws: for a history law `max_{n ≥ 𝒥} f_n/Z_f`;
for the ramp `1/Z_λ ≤ κ^cap_𝒥(λ) = min(e^{λΛ_ℛ}, κ_𝒥(λ), κ°_𝒥(λ))`, each of the three bounding
`1/Z_λ` (`κ°_𝒥(λ)` the size bound, V.D16). Hence `ς_{≥𝒥} ≤ ς^c_𝒥(λ)`, a finite computation from
the base's strata at orders one and two and the history's factors, never larger than with
`κ^run_j(λ, 𝒥)` replaced by `max(e^{λ Λ_ℛ}, max_i max_n f^{(i)}_n/Z^{(i)})` and
`(Σ_{n ≥ 𝒥} S_n(2))^{1/2}` by `1 − Σ_{n<𝒥} p_n`, that tends to zero as `𝒥 → ∞` whenever every
history law has a finite largest density ratio; and `gap_𝒥`, nondecreasing in its second argument on
`[0, ∞)`, is bounded by `gap_𝒥(λ, ς^c_𝒥(λ))`. The root clause (`x₀` standing for `κ_𝒥(λ)`) is
`stage_rampRatioBound_le_of_rootPotential_le`.

Reading: as `freeze_theory_of_derivations`; `ς_n` is `ς_n(Q_λ)` (the untruncated ramp as the
candidate, as in `ς_{≥𝒥}`); `N = N (j + 1)`; `K` is `κ^run_j(λ, 𝒥)`, the library
`CappedRamp.sharpDensityBound RatioCap.size` (the larger of `κ^cap_𝒥(λ)` and the history laws'
density ratios at or beyond `𝒥`); `P̄_n` is `sizeCollisionRate`, `S_n(2)` `sizeCollision`; "for the
ramp, `1/Z_λ ≤ κ^cap_𝒥(λ)`" is stated with the ramp's normaliser `Z` (its size law `p_n e^{−λ
ς_n}/Z`), together with the density bound it gives, `Q_λ(τ) ≤ κ^cap_𝒥(λ)·P(τ)` for every `τ`;
`κ^cap_𝒥(λ)` is the length-bound cap, the `cap` of `CappedRamp.RatioCap.size` (`min(rampRatioCap,
sizeRatioBound)`, i.e. `min(e^{λΛ_ℛ}, κ_𝒥(λ), κ°_𝒥(λ))`; one-sided: `κ_𝒥(λ)` and `κ°_𝒥(λ)` are upper
bounds only); "`max_{n ≥ 𝒥} f_n/Z_f` for a history law" is stated for every closure member of `F(P)`
(factors `f ≥ 0` of nonzero normaliser, the fallback included): its density ratio at or beyond `𝒥`
(`tailDensityRatio`) is the supremum of `f_n/Z_f` over the attainable sizes `n ≥ 𝒥`
(`attainableSizes s`); `ς^c_𝒥(λ)` is `CappedRamp.sharpTailBound RatioCap.size`, the coarser bound
`Ramp.crudeTailBound` (with `max_i e^{D_∞(μ_i‖P)}`, `RepeatPenalty.maxDensityRatio`); "tends to zero
as `𝒥 → ∞`" is stated under finite history density ratios; "bounded by `gap_𝒥(λ, ς^c_𝒥(λ))`" is read
at a finite `ς^c_𝒥(λ)`. "A finite computation" is carried by the definition. The bound on the
normaliser is stated at the truncated ramp `Q_{λ,𝒥}` too: the truncated ramp (`truncatedProjection`
at `𝒥`) has one normaliser `Z ∈ (0, 1]` with point and class masses `P·e^{−λ ς}/Z` over the classes
of `truncatedSize nodeCount 𝒥` and `1/Z ≤ κ^cap_𝒥(λ)` (the length-bound cap). "`κ°_𝒥(λ)` computed
from a lower bracket of `p_n` and upper brackets of `h_n` and `S_n(2)`" is stated with an upper
bracket `πb` of `P̄_n` (`sizeCollisionRate`) in place of the bracket of `S_n(2)`, which is more
general (an upper bracket `b` of `S_n(2)` gives `πb = b^{1/2}` by the second conjunct), at every
attainable `n < 𝒥` (`p_n ≠ 0`): `0 < pl n ≤ p_n`, `h_n ≤ hb n` (`h_n` the history staleness
`Ramp.historyStaleness`), `P̄_n ≤ πb n`; then `κ°_𝒥(λ)` (`CappedRamp.sizeRatioBound`) is at most
`min_n e^{λ(hb n + (n_j − 1)·πb n/pl n)}/pl n` over those `n`.

Widened: productivity `hG`, preconditioning `hpre` and the
frontier bound `hJ : 1 ≤ J` are not read. -/
theorem sizeCap_frontierCertificate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ) (Qlam : ProbabilityMeasure (G.Derivation s))
    (hQlam : Qlam =
      Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam)
    (sJ : ℝ≥0∞)
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount R hist
      (Qlam : Measure (G.Derivation s)) nj n) :
    (∀ n : ℕ, J ≤ n → Ramp.staleness (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount R hist (Qlam : Measure (G.Derivation s)) nj n ≤
      ((N (j + 1) - 1 : ℕ) : ℝ≥0∞) *
        CappedRamp.sharpDensityBound CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R hist nj lam J *
        Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount n) ∧
    (∀ n : ℕ, Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount n ≤
      Ramp.sizeCollision (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount n ^ ((1 : ℝ) / 2)) ∧
    (∀ τ : G.Derivation s, (Qlam : Measure (G.Derivation s)) {τ} ≤
      CappedRamp.RatioCap.size.cap Pm DerivationLaw.nodeCount R hist nj lam J *
        (Pm : Measure (G.Derivation s)) {τ}) ∧
    (∃ Z : ℝ, 0 < Z ∧
      (∀ n : ℕ, (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 →
        ((Qlam : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})).toReal =
          ((Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})).toReal *
            Real.exp (-((lam : ℝ) * (Ramp.staleness (Pm : Measure (G.Derivation s))
              DerivationLaw.nodeCount R hist (Qlam : Measure (G.Derivation s)) nj
                n).toReal)) / Z) ∧
      ENNReal.ofReal Z⁻¹ ≤
        CappedRamp.RatioCap.size.cap Pm DerivationLaw.nodeCount R hist nj lam J) ∧
    (∀ f : ℕ → ℝ≥0,
      ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount f ≠ 0 →
      ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount f ≠ ⊤ →
      Ramp.tailDensityRatio
          (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount f) (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount J =
        ⨆ n ∈ {n ∈ G.attainableSizes s | J ≤ n}, (f n : ℝ≥0∞) /
          ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount f) ∧
    sJ ≤ CappedRamp.sharpTailBound CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R hist nj lam J ∧
    CappedRamp.sharpTailBound CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R hist nj lam J ≤
      Ramp.crudeTailBound (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount R hist nj lam J ∧
    ((∀ i : Fin j,
        RepeatPenalty.maxDensityRatio (hist.law i) (Pm : Measure (G.Derivation s)) ≠ ⊤) →
      Tendsto (fun J' : ℕ => CappedRamp.sharpTailBound CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R hist
          nj lam J') atTop (𝓝 0)) ∧
    MonotoneOn (CappedRamp.stageGap CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R hist nj lam J)
      (Set.Ici 0) ∧
    (CappedRamp.sharpTailBound CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R hist nj lam J ≠ ⊤ →
      CappedRamp.stageGap CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R hist nj lam J sJ.toReal ≤
        CappedRamp.stageGap CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R hist nj lam J
          (CappedRamp.sharpTailBound CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R hist nj lam
            J).toReal) ∧
    (∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧
      (∀ τ : G.Derivation s,
        ((Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
            Measure (G.Derivation s)) {τ}).toReal =
          ((Pm : Measure (G.Derivation s)) {τ}).toReal *
            Real.exp (-((lam : ℝ) * (Ramp.staleness (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist
              (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
                Measure (G.Derivation s)) nj
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J τ)).toReal)) /
            Z) ∧
      (∀ c : ℕ∞,
        ((Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
            Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c})).toReal =
          ((Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c})).toReal *
            Real.exp (-((lam : ℝ) * (Ramp.staleness (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist
              (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
                Measure (G.Derivation s)) nj c).toReal)) / Z) ∧
      ENNReal.ofReal Z⁻¹ ≤
        CappedRamp.RatioCap.size.cap Pm DerivationLaw.nodeCount R hist nj lam J) ∧
    ∀ pl hb πb : ℕ → ℝ,
      (∀ n : ℕ, n < J →
        (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 →
          0 < pl n ∧
          pl n ≤ ((Pm : Measure (G.Derivation s))
            (DerivationLaw.nodeCount ⁻¹' {n})).toReal ∧
          (Ramp.historyStaleness (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount R hist nj n).toReal ≤ hb n ∧
          (Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount n).toReal ≤ πb n) →
      CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R hist nj lam J ≤
        ⨅ (n : ℕ) (_ : n < J)
          (_ : (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0),
          ENNReal.ofReal (Real.exp ((lam : ℝ) * (hb n + ((nj - 1 : ℕ) : ℝ) * πb n / pl n)) /
            pl n) := by
  exact Skeleton.sizeCap_frontierCertificate G s P hPp hPpos hPsub Pm hPm R N σ hN law j
    hist hhist nj hnj lam J Qlam hQlam sJ hsJ

/-! #### The counter skeleton — V.30 -/

open scoped Classical in
/-- **E-V-30(a)** (V.30(a), with V.D16, VII.25(a),(f)). For every base and
`𝒥 ≥ 1`: `G^𝒥` is an admissible CONSTRAIN install (VII.25(a)): never refused, since `𝒜_𝒥` accepts
every derivation; at most `𝒥` rules over each rule of `G` and `𝒥^{refs(p)}` productions over each
production `p` (VII.25(f)), the productions of `(R, k)` with `k < 𝒥` referencing classes below `k`
only.

Reading: `G` admissible as in the section conventions; `𝒜_𝒥` is `G.nodeCounter J` (states
`Fin J`, the index `i` the class `i + 1`) and `G^𝒥` the library `G.counterSkeleton s J` (the
preconditioned productive part of the constrained grammar, formed under the proof
`nodeCounter_not_isConstrainRefused` that its start derives, start `G.counterStart s J`); "never
refused" is `¬ IsConstrainRefused`; "admissible" is its charge-free clauses
(preconditioned at the fresh start, productive) and admissibility at the charge lifted by copying
(`liftedCharge s γ γ₀`, fresh start value `γ₀ > 0`) of every charge `γ` at which `G` is
admissible, and at the charge of every family holding the ticket (`UniformCostFamily`,
`HasSkeletonTickets`: a re-based family's charge on `G^𝒥` among them), as E-VII-25(a) reads
VII.25(a); the counts read the copies `(R, k)` of the preconditioned `G^𝒥` and the replicated
productions of the constrained grammar, as E-VII-25(f) does; "`(R, k)` with `k < 𝒥` references
classes below `k` only" is: at a copy of index `x.2` with class `x.2 + 1 < 𝒥`, every reference of
every production carries an index below `x.2`. -/
theorem counterSkeleton_admissible_install {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive) (J : ℕ) [NeZero J] :
    ¬ (G.nodeCounter J).IsConstrainRefused s ∧
    ((G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsPreconditioned
          (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).Productive) ∧
    (∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsAdmissibleGrammar
          (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J))
        ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)) ∧
    (∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsAdmissibleGrammar
          (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J))
        ((𝓕.family _).charge (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s)
            J)))) ∧
    (∀ R : V, Fintype.card
      {x : (G.nodeCounter J).ConstrainedRule s (nodeCounter_not_isConstrainRefused (hG s) J) //
        ∃ k : Fin J, x.1 = some ⟨R, k⟩} ≤ J) ∧
    (∀ (R : V) (p : G.Production R),
      ∑ k : {k : Fin J // some ⟨R, k⟩ ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
          ((G.nodeCounter J).constraintKept s) none ((G.nodeCounter
              J).isMaskProductive_of_not_isConstrainRefused
            (nodeCounter_not_isConstrainRefused (hG s) J))},
        Fintype.card {e : ((G.nodeCounter J).constrainedGrammar s
            (nodeCounter_not_isConstrainRefused (hG s) J)).Production ⟨some ⟨R, k.1⟩, k.2⟩ //
          e.1.1 = p} ≤ J ^ (∑ S : V, G.mult R p S)) ∧
    ∀ (x : Σ _ : V, Fin J)
      (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet ((G.nodeCounter
          J).constraintKept s)
          none ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
            (nodeCounter_not_isConstrainRefused (hG s) J)))
      (e : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).Production
          ⟨some x, h⟩),
          (x.2 : ℕ) + 1 < J →
        ∀ y : Σ S, Fin (G.mult x.1 e.1.1 S), (e.1.2 y : ℕ) < x.2 := by
  exact ⟨Skeleton.nodeCounter_not_isConstrainRefused (hG s) J,
      Skeleton.counterSkeleton_isPreconditioned_productive (hG s) J,
      fun _ h _ hγ₀
      => Skeleton.counterSkeleton_isAdmissibleGrammar_liftedCharge (hG s) J h hγ₀,
      Skeleton.counterSkeleton_isAdmissibleGrammar_of_hasSkeletonTickets (hG s) J,
      Skeleton.card_counterSkeleton_copies_le G s J _,
      Skeleton.sum_card_counterSkeleton_production_le G s J _, fun x h e hx y =>
      Skeleton.counterSkeleton_child_lt s J _ x h e hx y⟩

/-- **E-V-30(b)** (V.30(b), with VII.25(b)). For every base and `𝒥 ≥ 1`:
forgetting the counter is a bijection from the derivations of `G^𝒥` from `s_𝒥` onto `Der(s)`, node
for node below the fresh root, preserving shape and, under the lifted charge, accumulated charge up
to the fresh root's `γ₀` (VII.25(b)); the length of the image is the class of the start
production's child when `< 𝒥`, and `≥ 𝒥` otherwise.

Reading: as `counterSkeleton_admissible_install`; forgetting is the library `(G.nodeCounter
J).constrainedForget s` (optional-valued) on the derivations of the constrained grammar from its
fresh start; "a bijection onto `Der(s)`" is: defined everywhere, injective, onto every derivation of
`G` from `s` (the node counter accepts every derivation); shape is read as the node count, one above
the image's (E-VII-25(b)'s reading); the start production's child is the copy `(s, q)` of the root's
accepting state `q`, which is the image's state; "the length of the image is its class when `< 𝒥`,
and `≥ 𝒥` otherwise" is `min(|τ|, 𝒥) = q + 1`; the lifted charge's fresh start value is read as a
function `γ₀` on the states, one fresh start production per state (the constant value of V.D16 an
instance; its values off the accepting states are read by no kept production), and the accumulated
charge of the lifted derivation is `γ₀ q` plus the image's. -/
theorem constrainedForget_nodeCounter_bijective {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (hG : G.Productive) (J : ℕ) [NeZero J]
    (γ : G.ProdFun) :
    (∀ τ' : ((G.nodeCounter J).constrainedGrammar s (nodeCounter_not_isConstrainRefused (hG s)
        J)).Derivation ((G.nodeCounter J).constrainedStart s (nodeCounter_not_isConstrainRefused
            (hG s)
        J)),
      ∃ τ : G.Derivation s, (G.nodeCounter J).constrainedForget s
        (nodeCounter_not_isConstrainRefused (hG s) J) τ' = some τ) ∧
    (∀ (τ₁ τ₂ : ((G.nodeCounter J).constrainedGrammar s (nodeCounter_not_isConstrainRefused (hG
        s)
        J)).Derivation ((G.nodeCounter J).constrainedStart s (nodeCounter_not_isConstrainRefused
            (hG s)
        J))) (τ : G.Derivation s),
      (G.nodeCounter J).constrainedForget s (nodeCounter_not_isConstrainRefused (hG s) J) τ₁ =
          some τ →
        (G.nodeCounter J).constrainedForget s (nodeCounter_not_isConstrainRefused (hG s) J) τ₂ =
          some τ → τ₁ = τ₂) ∧
    (∀ τ : G.Derivation s, ∃ τ' : ((G.nodeCounter J).constrainedGrammar s
        (nodeCounter_not_isConstrainRefused (hG s) J)).Derivation ((G.nodeCounter
            J).constrainedStart s
        (nodeCounter_not_isConstrainRefused (hG s) J)),
      (G.nodeCounter J).constrainedForget s (nodeCounter_not_isConstrainRefused (hG s) J) τ' =
        some τ) ∧
    ∀ (τ' : ((G.nodeCounter J).constrainedGrammar s (nodeCounter_not_isConstrainRefused (hG s)
        J)).Derivation ((G.nodeCounter J).constrainedStart s (nodeCounter_not_isConstrainRefused
            (hG s)
        J))) (τ : G.Derivation s),
      (G.nodeCounter J).constrainedForget s (nodeCounter_not_isConstrainRefused (hG s) J) τ' =
          some τ →
        DerivationLaw.nodeCount τ' = DerivationLaw.nodeCount τ + 1 ∧
        ∃ q : {q : Fin J // q ∈ (G.nodeCounter J).accepting},
          (G.nodeCounter J).evalState τ = some q.1 ∧
          min (DerivationLaw.nodeCount τ) J = (q.1 : ℕ) + 1 ∧
          ∀ γ₀ : Fin J → ℝ,
            BlockLift.derivCharge ((G.nodeCounter J).constrainedCharge s
                (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀) τ' =
              γ₀ q.1 + BlockLift.derivCharge γ τ := by
  exact ⟨fun τ' => ((G.nodeCounter J).constrainedForget_isSome s
      (Skeleton.nodeCounter_not_isConstrainRefused (hG s) J) τ').imp fun _ h => h.1, fun _
      _ _ h₁ h₂ => (G.nodeCounter J).constrainedForget_injective s _ h₁ h₂, fun τ =>
      (G.nodeCounter J).exists_constrainedForget_eq s τ (Skeleton.nodeCounter_isAcceptedBy
      J τ), fun _ _ hf => ⟨(G.nodeCounter J).nodeCount_constrainedForget s _ hf,
      Skeleton.exists_sizeClass_derivCharge_counterForget _ γ hf⟩⟩

/-- **E-V-30(c)** (V.30(c), with V.D17). For every base and `𝒥 ≥ 1`: for every
`Q ∈ F_𝒥(P)`, the law of `Q` on `G^𝒥` (V.D17) is proper, strictly positive on the productive part
and subcritical (its expected size is at most `max_n f_n / Z_f` times the base's), and its
forgetting image is `Q`; hence it is the pricing of `G^𝒥` at exactly one share vector at every
positive charge — at the charge lifted by copying (I.21) and at a re-based family's charge on the
cut of `G^𝒥` alike (I.22); a member of the closure with zero classes is likewise the pricing of the
counter skeleton masked at the start to its positive classes (I.23).

Reading: as `counterSkeleton_admissible_install`, base as in the section conventions; a member of
`F_𝒥(P)` is named by a strictly positive class factor `f : ℕ → ℝ` read at the classes `1, …, 𝒥`
(every member arises so: its factor on the classes `min(n, 𝒥)` of `truncatedSize nodeCount J`), `Q`
being `factorLaw Pm (truncatedSize nodeCount J) (c ↦ f(c))`; "the law of `Q` on `G^𝒥`" is the
library `G.counterLaw s J P f` (on the preconditioned `G^𝒥`) and its rows on the constrained grammar
`G.counterRows s J P f`, where forgetting is read; "its forgetting image is `Q`" is pointwise:
a derivation of `G^𝒥` carries the likelihood `Q(τ)` of its image `τ`; the expected size is read on
the image (`lawMeanSize`; the lifted derivation adds the fresh root), `max_n f_n` over the classes
`1, …, 𝒥`; "every positive charge" is every `IsPositiveCharge` of `G^𝒥` (the lifted charge
`liftedCharge s γ γ₀` among them, `isPositiveCharge_counterLiftedCharge`), and "a re-based
family's charge on the cut" is every positive charge of `Condensation.cutGraph G^𝒥`, whose chart is
read onto the assignments of `G^𝒥` (E-I-22's reading); a closure member is a factor `f ≥ 0` of
nonzero normaliser, its positive classes `positiveClasses J f`, the masked skeleton, law and
start as library (`maskedCounterSkeleton`, `maskedCounterLaw`), its rows on the masked constrained
grammar the library `startRowRows` of `keepAccepting` at the factor's start row, and forgetting that
automaton's `constrainedForget`.

Widened: on the masked skeleton the sign of `f` is read by the likelihood clause only; the safety of
the law and the unique share vector hold for every `f` of nonzero normaliser. -/
theorem counterLaw_safe_existsUnique_chart {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (J : ℕ) [NeZero J] :
    (∀ f : ℕ → ℝ, (∀ n, 0 < f n) →
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsProperLaw
          (G.counterLaw s J
          (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsPositiveLaw
          (G.counterLaw s
          J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsSubcriticalLaw
          (G.counterLaw
          s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
      lawMeanSize G s (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (f c.toNat).toNNReal)) ≤
        (⨆ n ∈ Finset.Icc 1 J, ENNReal.ofReal (f n)) /
            ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) *
          lawMeanSize G s (Pm : Measure (G.Derivation s)) ∧
      (∀ (τ' : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).Derivation
            (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)))
          (τ : G.Derivation s),
        (G.nodeCounter J).constrainedForget s (nodeCounter_not_isConstrainRefused (hG s) J) τ' =
            some τ →
          τ'.prob (G.counterRows s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) =
            (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) {τ}).toReal) ∧
      (∀ γ' : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).ProdFun,
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsPositiveCharge
              γ' →
        ∃! w : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).ProdFun,
            (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsShareVector
                w ∧
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).chart γ' w =
              G.counterLaw
              s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
      ∀ γcut : (Condensation.cutGraph (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused
          (hG s)
          J))).ProdFun,
        (Condensation.cutGraph (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s)
            J))).IsPositiveCharge γcut →
        ∃! w : (Condensation.cutGraph (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused
            (hG s)
            J))).ProdFun,
          (Condensation.cutGraph (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG
              s)
              J))).IsShareVector w ∧
          (Condensation.cutGraph (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG
              s)
              J))).chart γcut w =
            G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
    ∀ (f : ℕ → ℝ)
      (hZ : ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (f c.toNat).toNNReal) ≠ 0),
      (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused
          _ J hZ)).IsProperLaw
        (G.maskedCounterLaw s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused
            _ J hZ) P f) ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused
          _ J hZ)).IsPositiveLaw
        (G.maskedCounterLaw s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused
            _ J hZ) P f) ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused
          _ J hZ)).IsSubcriticalLaw
        (G.maskedCounterLaw s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused
            _ J hZ) P f) ∧
      ((∀ n, 0 ≤ f n) → ∀ (τ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).Derivation
            (G.maskedCounterStart s J (positiveClasses J f)
              (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ))) (τ : G.Derivation
                  s),
        ((G.nodeCounter J).keepAccepting (positiveClasses J f)).constrainedForget s
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) τ' = some τ →
          τ'.prob (((G.nodeCounter J).keepAccepting (positiveClasses J f)).startRowRows s
              (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P
              (((G.nodeCounter J).keepAccepting (positiveClasses J f)).rootStateStartRow s P
                fun k => f ((k : ℕ) + 1))) =
            (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) {τ}).toReal) ∧
      ∀ γ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun,
        (G.maskedCounterSkeleton s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsPositiveCharge γ' →
        ∃! w : (G.maskedCounterSkeleton s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun,
          (G.maskedCounterSkeleton s J (positiveClasses J f)
              (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsShareVector w ∧
          (G.maskedCounterSkeleton s J (positiveClasses J f)
              (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).chart γ' w =
            G.maskedCounterLaw s J (positiveClasses J f)
                (keepAccepting_positiveClasses_not_isConstrainRefused
                _ J hZ) P f := by
  exact ⟨fun f hf => ⟨(Skeleton.counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp
      hPsub hPpos (hG s) J (fun _ => hf _)).1,
      (Skeleton.counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos (hG
      s) J (fun _ => hf _)).2.1,
      (Skeleton.counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos (hG
      s) J (fun _ => hf _)).2.2, Skeleton.lintegral_nodeCount_factorLaw_le _ J f,
      Skeleton.prob_counterRows_eq_factorLaw_of_measure hPp hPpos hPsub Pm hPm J _ hf,
      fun _ hγ' => Skeleton.counterLaw_existsUnique_chart_eq hPp hPsub hPpos (hG s) J hf
        hγ',
      fun _ hγcut => Skeleton.counterLaw_existsUnique_chart_eq_cutGraph hPp hPsub hPpos
      (hG s) J hf hγcut⟩, Skeleton.maskedCounterLaw_theory_of_measure hPp hPpos hPsub Pm
      hPm J⟩

/-- **E-V-30(d)** (V.30(d), with V.D17, III.19(a)). For every base and
`𝒥 ≥ 1`: the rows below the start are the base's conditional rows given the count class and do not
depend on `Q`, and the rows and solved charges of a class below two frontiers agree across them:
at a fixed frontier the stage step moves the start row alone, and a frontier change re-solves the
saturated class and the classes above the old frontier only (III.19(a), the lower classes being
the unchanged rules).

Reading: as `counterLaw_safe_existsUnique_chart`; "the base's conditional rows given the count
class" is V.D17's formula `P(p|R)·Π_i p_{S_i}(k_i)/p_R(k)` with `p_R(k)` the base's probability from
`R` of the class `min(|τ|, 𝒥) = k` (read through the derivation measure, so `Q`'s factor `f` does
not appear); "agree across frontiers" is carried by a `𝒥`-free formula at every class below the
frontier (`k < 𝒥`): the rows there read the exact lengths `|τ| = k`, and the expected charge at the
copy `(R, k)` under the charge lifted by copying (`expectedCharge` at `liftedCharge s γ γ₀`, E-I-20)
is the base's expected charge from `R` given the length `k` — the same at every frontier
above
`k`, at every factor and at every start value; "the stage step moves the start row alone" and
"re-solves ... the classes above the old frontier only" are these facts read across stages, not
separate propositions. -/
theorem counterLaw_copy_eq_derivationMeasure_cond {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (J : ℕ) [NeZero J] :
    (∀ (f : ℕ → ℝ) (x : Σ _ : V, Fin J)
        (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
            ((G.nodeCounter J).constraintKept s) none
            ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
              (nodeCounter_not_isConstrainRefused (hG s) J)))
        (e : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).Production
            ⟨some x,
            h⟩),
      G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f ⟨some x, h⟩ e =
        P x.1 e.1.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
          (G.derivationMeasure P hPp y.1
            {τ | min (DerivationLaw.nodeCount τ) J = (e.1.2 y : ℕ) + 1}).toReal) /
          (G.derivationMeasure P hPp x.1
            {τ | min (DerivationLaw.nodeCount τ) J = (x.2 : ℕ) + 1}).toReal) ∧
    (∀ (f : ℕ → ℝ) (x : Σ _ : V, Fin J)
        (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
            ((G.nodeCounter J).constraintKept s) none
            ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
              (nodeCounter_not_isConstrainRefused (hG s) J)))
        (e : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).Production
            ⟨some x,
            h⟩), (x.2 : ℕ) + 1 < J →
      G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f ⟨some x, h⟩ e =
        P x.1 e.1.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
          (G.derivationMeasure P hPp y.1
            {τ | DerivationLaw.nodeCount τ = (e.1.2 y : ℕ) + 1}).toReal) /
          (G.derivationMeasure P hPp x.1
            {τ | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1}).toReal) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ → ∀ γ₀ : ℝ, 0 < γ₀ → ∀ f : ℕ → ℝ, (∀ n, 0 < f n) →
      ∀ (x : Σ _ : V, Fin J)
        (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
            ((G.nodeCounter J).constraintKept s) none
            ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
              (nodeCounter_not_isConstrainRefused (hG s) J))),
        (x.2 : ℕ) + 1 < J →
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).expectedCharge
              ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ
                  γ₀)
              (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ⟨some x, h⟩ =
            (∫⁻ τ in {τ : G.Derivation x.1 | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1},
                G.accumulatedCharge γ x.1 τ ∂G.derivationMeasure P hPp x.1).toReal /
              (G.derivationMeasure P hPp x.1
                {τ | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1}).toReal := by
  exact ⟨fun f x h e => Skeleton.counterLaw_copy_eq_derivationMeasure hPp hPsub s J _ f x
      h e, fun f x h e hx => Skeleton.counterLaw_copy_eq_of_lt hPp hPsub s J _ f x h e hx,
      fun _ hγ _ hγ₀ _ hf x h hx => Skeleton.expectedCharge_counterLaw_copy hPp hPsub
      hPpos (hG s) J hγ hγ₀ (fun _ => hf _) x h hx⟩

/-! #### Discovery, certificates and the run — V.17, V.20, V.22, V.31 -/

/-- **E-V-17(a)** (V.17(a), with V.D15). Run the sweep (V.D15) on a base with a
cyclic component reachable from `s`, at any repeat measure. Every stage keeps the base's exponent:
`β*(μ_j) = β*(P)` at every stage (the factors of a stage law are bounded above and below, so its
powered sums are finite at exactly the base's orders, II.11).

Reading: a productive grammar and the base as in the section conventions; the repeat measure is any
`R : RepeatMeasure` on `Der(s)` (V.D13(b)); the sweep is the recursion over the stages
`CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` at a budget `δ > 0`, a tolerance `η > 0`
and a clock with slack; `β*(μ_j)` is the critical order of the stage law's point masses
(`StageClock.lawCriticalOrder`, in `EReal`; the stage law is a law on `Der(s)`, realised on the
counter skeleton with the same point masses, E-V-30(c)) and `β*(P)` the base's discovery exponent
`G.discoveryExponent P s`, compared in `EReal`. The parenthesis gives the reason and is not part of
the theorem.

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1` are not read. -/
theorem lawCriticalOrder_stageLaws_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∀ j : ℕ, StageClock.lawCriticalOrder
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j :
          Measure (G.Derivation s)) = (G.discoveryExponent P s : EReal) := by
  exact fun j => CappedRamp.lawCriticalOrder_stageLaws_of_derivations hG hPp hPpos
    hPsub CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη j

/-- **E-V-17(b)** (V.17(b)). Run the sweep on a base with a cyclic component
reachable from `s`, at any repeat measure. The rate `1 − δ`: `𝔼 U(N_{j+1}) ≥ (1 − δ) N_{j+1}` at
every checkpoint (the budget, V.D15, and domination (M1), V.D13(b)), hence
`𝔼 U(N) ≥ (1 − δ)(N − Δ)/e` at every `N ≥ N_1`; almost surely `liminf_N U(N)/N ≥ (1 − δ)/e` and
`ln U(N)/ln N → 1` (II.17(d) with Borel–Cantelli along the checkpoints; `U` is nondecreasing in
`N`).

Reading: as `lawCriticalOrder_stageLaws_of_derivations`, on a productive grammar and at a budget
`δ ∈ (0, 1)`; the run is the library product law `StageClock.sweepMeasure N law` of the stage laws
`law = CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` (stage `0` absorbs the draws below
`N 0`), `U(n)` the library `ProbabilityTheory.Occupancy.distinctCountUpto n`; `𝔼 U` is the integral
under the run; `liminf` is the real `liminf` of the bounded sequence `U(n)/n ∈ [0, 1]`; `e` is
`Real.exp 1`. The parentheses give the reasons and are not part of the theorem.

Widened: preconditioning `hpre` is not read. -/
theorem stageLaws_discovery_rate_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    (∀ j : ℕ, (1 - δ) * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂StageClock.sweepMeasure N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N)) ∧
    (∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N)) ∧
    (∀ᵐ ω ∂StageClock.sweepMeasure N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N),
      (1 - δ) / Real.exp 1 ≤
        liminf (fun n : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto n ω / n) atTop) ∧
    ∀ᵐ ω ∂StageClock.sweepMeasure N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N),
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1) := by
  exact CappedRamp.stageLaws_discovery_rate_of_derivations hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hδ1 hη

/-- **E-V-17(d), witness** (V.17(d)). Witness that (a) and (b) differ. On `S → a⟨S⟩ | b` every size
carries one derivation; the base's exponent is `β*(P) = 0` (the reach is rigid, II.16(b)) and every
stage law at a fixed count discovers logarithmically, while (b) holds along the sweep at every
repeat measure; `U(N)` is at most the largest length drawn, and (b) forces the stage's saturated
class to supply at least `(1 − δ − 1/e) N_{j+1} − O(ln N_{j+1})` new lengths, so that for
`δ < 1 − 1/e` the frontier grows at least linearly in the count.

The phrase "(b) holds along the sweep" is E-V-17(b) at this grammar (a cyclic component is
reachable, stated here) and is not restated. The general sentence "when every reachable cyclic
component is rigid, `β*(P) = 0`" is II.16(b)'s and is stated here at the witness only.
Reading: the skeleton is `chainTruncationGrammar` (`S = 0`; production `0` is `a⟨S⟩`), its one
cyclic component `{S}` reachable and rigid (`Condensation.IsRigid`, II.D9); a base is proper,
strictly positive, subcritical rows; the repeat measure is any `R : RepeatMeasure`; "every size
carries one derivation" is the exact count; "a stage law at a fixed count discovers logarithmically"
is: the expected number of distinct derivations among `M` independent draws of the stage law
(`Occupancy.DrawFamily.single`) is at most `C ln M` for a constant `C` of the stage; "`U(N)` is at
most the largest length drawn" is pathwise; the last clause is read as its conclusion on the
frontier: the frontier `𝒥_j` of the sweep (`CappedRamp.truncationLevel RatioCap.size` of stage `j`
against its history) is at least `(1 − δ − 1/e) N_{j+1} − C ln N_{j+1}` for one constant `C`, a
bound that is linear in the count when `δ < 1 − 1/e` and says nothing for larger `δ` (the classes
below the frontier supply the new lengths; inside the saturated class the stage law is the base's
geometric tail, which supplies `O(ln N_{j+1})` of them).

Kept, though the proof does not read it: that `P` is strictly positive, in the clause on the
discovery exponent, and `δ < 1`. The bases of the program are strictly positive, and a budget lies
in `(0, 1)`. -/
theorem witness_chainTruncationGrammar_truncationLevel_linear :
    (∀ n : ℕ, DerivationSizeCount.exactCount chainTruncationGrammar 0 n = if 1 ≤ n then 1 else 0) ∧
    ¬ Condensation.IsAcyclicBelow chainTruncationGrammar 0 ∧
    Condensation.cycComponents chainTruncationGrammar = {{0}} ∧ Condensation.IsRigid
        chainTruncationGrammar {0} ∧
    (∀ P : chainTruncationGrammar.ProdFun, chainTruncationGrammar.IsProperLaw P
        → chainTruncationGrammar.IsPositiveLaw P →
      chainTruncationGrammar.IsSubcriticalLaw P → chainTruncationGrammar.discoveryExponent P 0 = 0)
          ∧
    (∀ (n : ℕ) (ω : ℕ → chainTruncationGrammar.Derivation 0),
      ProbabilityTheory.Occupancy.distinctCountUpto n ω ≤
        (((Finset.range n).sup fun i => DerivationLaw.nodeCount (ω i) : ℕ) : ℝ)) ∧
    ∀ (P : chainTruncationGrammar.ProdFun) (hPp : chainTruncationGrammar.IsProperLaw P),
      chainTruncationGrammar.IsPositiveLaw P → chainTruncationGrammar.IsSubcriticalLaw P →
      ∀ Pm : ProbabilityMeasure (chainTruncationGrammar.Derivation 0),
        (Pm : Measure (chainTruncationGrammar.Derivation 0))
            = chainTruncationGrammar.derivationMeasure P hPp 0 →
      ∀ R : RepeatMeasure (chainTruncationGrammar.Derivation 0),
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        (∀ j : ℕ, ∃ C : ℝ, ∀ M : ℕ, 2 ≤ M →
          (Occupancy.DrawFamily.single
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N j :
                Measure (chainTruncationGrammar.Derivation 0)) M).expectedDistinct.toReal ≤
            C * Real.log M) ∧
        ∃ C : ℝ, ∀ j : ℕ,
          (1 - δ - Real.exp (-1)) * N (j + 1) - C * Real.log (N (j + 1)) ≤
            (CappedRamp.truncationLevel CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η
              (StageClock.earlierStages N
                (CappedRamp.stageLaws CappedRamp.RatioCap.size
                    Pm DerivationLaw.nodeCount R δ η N) j)
              (StageClock.stageDrawCount N (N (j + 1)) j) : ℝ) := by
  exact CappedRamp.chain_witness.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
      h.imp_right fun h => h.imp_right fun h => h.imp_right fun h P hPp hPpos hPsub Pm hPm R => h P
      hPp hPpos hPsub Pm hPm CappedRamp.RatioCap.size R

/-! #### V.17(c), (c′): the per-stage floor; the exponent–strength bound -/

/-- **E-V-17(c)** (V.17(c), with V.D9(a), V.D15). Run the sweep on a base with a cyclic component
reachable from `s`, at any repeat measure. A floor on what every stage adds, positive when
`δ < 1 − 1/e`: at every stage `j`, `𝔼[U(N_{j+1}) − U(N_j)] ≥ n_j − δ N_{j+1}`, hence
`𝔼[U(N_{j+1}) − U(N_j)] ≥ (1 − δe/(e − 1)) n_j` (the clock has `N_{j+1} ≥ e N_j`, V.D9(a), so
`N_{j+1} ≤ e n_j/(e − 1)`).

Reading: as `stageLaws_discovery_rate_of_derivations` (a productive grammar, base, any repeat
measure `R`, the sweep `CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` at a budget
`δ > 0`, a tolerance `η > 0`, a clock with slack, the run `sweepMeasure`, `U(n)` the library
`distinctCountUpto n`); `𝔼[U(N_{j+1}) − U(N_j)]` is the difference of the two expectations (each `U`
is bounded, so integrable); `n_j` is read as `N_{j+1} − N_j` at every `j` (V.D9(f)'s stage size for
`j ≥ 1`), in `ℝ`; the raw form and the `(1 − δe/(e − 1))` form are both stated (the second is the
first with the clock's `e N_j ≤ N_{j+1}`).

Widened: preconditioning `hpre`, the bound `hδ1 : δ < 1` and
the premise `1 ≤ j` of the conclusion are not read. -/
theorem stageLaws_stage_gain_of_derivations {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∀ j : ℕ,
      (N (j + 1) : ℝ) - N j - δ * N (j + 1) ≤
          (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂StageClock.sweepMeasure
              N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N)) -
            ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ∧
        (1 - δ * Real.exp 1 / (Real.exp 1 - 1)) * ((N (j + 1) : ℝ) - N j) ≤
          (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂StageClock.sweepMeasure
              N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N)) -
            ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) := by
  exact fun j => CappedRamp.stageLaws_stage_gain_of_derivations hG hPp hPpos
    hPsub CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη j

/-- **E-V-17(c′), the exponent–density-ratio bound** (V.17(c′), with V.18, V.29(c), II.18(a)). Run
the sweep on a base with a cyclic component reachable from `s`, at any
repeat measure. With `ζ_j := ln ν_{μ_j}(n̲_j)/ln n̲_j` (V.18): the stage law's factors are at most
`e^{D_∞(μ_j‖P)}`, its largest density ratio against the base (at most `e^{λ_j Λ_ℛ}`, V.29(c)), so by
the counting ceiling `ν_P(x) ≤ x^β Y_β(P)` (II.18(a)),
`ζ_j ≤ β(1 + D_∞(μ_j‖P)/ln n̲_j) + ln Y_β(P)/ln n̲_j` for every `β ∈ (β*(P), 1]`.

At the exact measure, whose gradient bound is `1`, the density ratio is at most `e^{λ_j}`:
`exactMeasure_lawStageExponent_le_strength`.
Reading: as `stageLaws_discovery_rate_of_derivations`, on a productive grammar and at a
budget `δ > 0`; `e^{D_∞(μ_j‖P)}` is `RepeatPenalty.maxDensityRatio` of the stage law against the
base's law (in `[0, ∞]`, read through `toReal` in the logarithm; finite by the first conjunct); "at
most `e^{λ_j Λ_ℛ}`" is the first conjunct, with `λ_j` the strength `sweepStrength` read through
`toReal` (finite at every stage along the sweep with a cyclic reach: the frontier qualifies,
E-V-28(d), so the reading is not a junk `0`) and `Λ_ℛ` the gradient bound of stage `j` (`R.bound`
against the stage's history and draw count); `ζ_j` is the library `StageClock.lawStageExponent N law
j` of the stage laws `law = CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` (`ν` the
counting function of the law's point masses, `n̲_j = StageClock.certifiedLength N j ≥ 2`, so `ln
n̲_j > 0`); `Y_β(P)` is `G.poweredSum P β s`, read through `toReal` (finite for `β > β*(P)`);
`β*(P)` is `G.discoveryExponent P s`; stated at every stage `j` and every real `β` with `β*(P) < β ≤
1`.

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1` are not read. -/
theorem lawStageExponent_stageLaws_le_maxDensityRatio {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    (∀ j : ℕ, RepeatPenalty.maxDensityRatio
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j :
            Measure (G.Derivation s))
          (Pm : Measure (G.Derivation s)) ≤
        ENNReal.ofReal (Real.exp ((sweepStrength G s Pm R δ η N j).toReal *
          R.bound (StageClock.earlierStages N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) j)
            (StageClock.stageDrawCount N (N (j + 1)) j)))) ∧
    ∀ (j : ℕ) (β : ℝ), G.discoveryExponent P s < β → β ≤ 1 →
      StageClock.lawStageExponent N
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N) j ≤
        β * (1 + Real.log (RepeatPenalty.maxDensityRatio
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N j :
                Measure (G.Derivation s))
              (Pm : Measure (G.Derivation s))).toReal /
            Real.log (StageClock.certifiedLength N j)) +
          Real.log (G.poweredSum P β s).toReal / Real.log (StageClock.certifiedLength N j) := by
  exact ⟨fun j => CappedRamp.maxDensityRatio_stageLaws_le_of_derivations hG hPp
    hPpos hPsub CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη j, fun j β h₁ h₂ =>
    CappedRamp.lawStageExponent_stageLaws_le_of_derivations hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη j β h₁ h₂⟩

/-- **E-V-17(c′), the consequence for `ζ_j → 1`** (V.17(c′)). Run the sweep on a
base with a cyclic component reachable from `s`, at any repeat measure. Hence `ζ_j → 1` along the
sweep only if `liminf_j D_∞(μ_j‖P)/ln n̲_j ≥ (1 − β*(P))/β*(P)` when `β*(P) > 0`, and only if
`D_∞(μ_j‖P)/ln n̲_j → ∞` when `β*(P) = 0`: a stage reads exponent one only where the ramp fades its
base ever harder.

That the run's exponent is one is E-V-17(b), which reads no stage exponent; the exact measure's form
with `λ_j` in place of `D_∞(μ_j‖P)` is `exactMeasure_lawStageExponent_le_strength`.
Reading: as `lawStageExponent_stageLaws_le_maxDensityRatio`; "only if" is the implication from `ζ_j
→ 1`; the real `liminf` is stated in eventual form (`∀ c < (1 − β*)/β*`, eventually `c ≤
D_∞(μ_j‖P)/ln n̲_j`), free of the junk of a real `liminf` of a sequence unbounded above;
`D_∞(μ_j‖P)/ln n̲_j → ∞` is `Tendsto … atTop atTop`; "a stage reads exponent one only where the ramp
fades its base ever harder" describes this and is not a further claim.

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1` are not read. -/
theorem maxDensityRatio_of_tendsto_lawStageExponent_of_derivations {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    Tendsto (StageClock.lawStageExponent N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N)) atTop (𝓝 1) →
      (0 < G.discoveryExponent P s →
        ∀ c : ℝ, c < (1 - G.discoveryExponent P s) / G.discoveryExponent P s →
          ∀ᶠ j : ℕ in atTop, c ≤ Real.log (RepeatPenalty.maxDensityRatio
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N j :
                Measure (G.Derivation s))
              (Pm : Measure (G.Derivation s))).toReal /
            Real.log (StageClock.certifiedLength N j)) ∧
      (G.discoveryExponent P s = 0 →
        Tendsto (fun j : ℕ => Real.log (RepeatPenalty.maxDensityRatio
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N j :
                Measure (G.Derivation s))
              (Pm : Measure (G.Derivation s))).toReal /
          Real.log (StageClock.certifiedLength N j)) atTop atTop) := by
  exact fun hζ => CappedRamp.maxDensityRatio_of_tendsto_lawStageExponent_of_derivations
    hG hPp hPpos hPsub CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη hζ

/-- **E-V-20(a)** (V.20(a), with V.18(e), V.19(a)). Run the sweep (V.D15) on a base. The run
transfer applies in its law-generic form to every sequence of laws on `Der(s)` — the sequence of
stage laws, read on `Der(s)` through the forgetting bijections, among them (it is a function of
`(B, ℛ, δ, ε_tr, (N_j))` alone, fixed before any draw, V.D15) — and V.18's proof reads each law only
on a countable set (V.18(e)), so laws drawn on different counter skeletons and read on `Der(s)` are
covered: `ζ_j ≤ 1`; `liminf_N ln U(N)/ln N ≥ liminf_j ζ_j` almost surely when the right side is
positive; `ζ_j → 1` gives exponent one — and `ζ_j ≥ cert_{μ_j}(n̲_j)` at every stage at which a
tuple qualifies (V.19(a), read on the counter skeleton's law).

Reading: a productive grammar and the base as in the section conventions; the laws `law`
are any sequence of probability laws on `Der(s)`; the sweep's stage laws
`CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` at any repeat measure `R` (laws on
`Der(s)`, the forgetting images of the counter-skeleton laws, E-V-30(c)) are one instance, and "a
function of `(B, ℛ, δ, ε_tr, (N_j))` alone, fixed before any draw" is carried by that object's
arguments (no draw, no score) and is not a proposition; `ζ_j` is
`StageClock.lawStageExponent N law j`, the run `StageClock.sweepMeasure N law`, `U(n)`
`ProbabilityTheory.Occupancy.distinctCountUpto n`, real `liminf`s as in E-V-18; `n̲_j` is
`StageClock.certifiedLength N j`; "read on the counter skeleton's law" is: whenever the stage law
is the forgetting image of the law of a class factor `f` on `G^𝒥` (a member of `F_𝒥(P)`, `f > 0`, or
— the fallback — a closure member, `f ≥ 0`, on the masked skeleton), `cert` is II.D11's floored
certificate (`WideningGrid.flooredCertExponent`) of that law's strata from the fresh start, and a
tuple qualifies at `n̲_j` on those strata; stated at every grid and every such `𝒥`, `f`.

Widened: preconditioning `hpre`, the bounds `hδ`, `hδ1`, `hη` and the
identification `hlaw` of `law` with the sweep's stage laws (and with them the repeat measure `R` and
the parameters `δ`, `η`) are not read: the conclusions hold for every sequence of laws `law`. -/
theorem lawStageExponent_transfer_of_counterLaw {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) :
    (∀ j, StageClock.lawStageExponent N law j ≤ 1) ∧
    (0 < liminf (StageClock.lawStageExponent N law) atTop →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        liminf (StageClock.lawStageExponent N law) atTop ≤
          liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) /
            Real.log n) atTop) ∧
    (Tendsto (StageClock.lawStageExponent N law) atTop (𝓝 1) →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω)
            / Real.log n)
          atTop (𝓝 1)) ∧
    (∀ (j J : ℕ) [NeZero J] (f : ℕ → ℝ), (∀ n, 0 < f n) →
      (law j : Measure (G.Derivation s)) =
        ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (f c.toNat).toNNReal) →
      ∀ g : WideningGrid,
        (∃ p ∈ g.gridTuples (StageClock.certifiedLength N j),
          WideningGrid.Qualifies
            ((G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).strataSum
                (G.counterLaw
                s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) (G.counterStart s J
                (nodeCounter_not_isConstrainRefused (hG s) J)))
            (StageClock.certifiedLength N j) p) →
        g.flooredCertExponent
            ((G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).strataSum
                (G.counterLaw
                s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) (G.counterStart s J
                (nodeCounter_not_isConstrainRefused (hG s) J)))
            (StageClock.certifiedLength N j) ≤
          StageClock.lawStageExponent N law j) ∧
    ∀ (j J : ℕ) [NeZero J] (f : ℕ → ℝ), (∀ n, 0 ≤ f n) →
      ∀ hlaw : (law j : Measure (G.Derivation s)) =
        ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (f c.toNat).toNNReal),
      ∀ g : WideningGrid,
        (∃ p ∈ g.gridTuples (StageClock.certifiedLength N j),
          WideningGrid.Qualifies
            ((G.maskedCounterSkeleton s J (positiveClasses J f)
                (keepAccepting_positiveClasses_not_isConstrainRefused _ J
                (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))).strataSum
              (G.maskedCounterLaw s J (positiveClasses J f)
                  (keepAccepting_positiveClasses_not_isConstrainRefused _ J
                  (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw)) P f)
              (G.maskedCounterStart s J (positiveClasses J f)
                  (keepAccepting_positiveClasses_not_isConstrainRefused _ J
                  (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))))
            (StageClock.certifiedLength N j) p) →
        g.flooredCertExponent
            ((G.maskedCounterSkeleton s J (positiveClasses J f)
                (keepAccepting_positiveClasses_not_isConstrainRefused _ J
                (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))).strataSum
              (G.maskedCounterLaw s J (positiveClasses J f)
                  (keepAccepting_positiveClasses_not_isConstrainRefused _ J
                  (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw)) P f)
              (G.maskedCounterStart s J (positiveClasses J f)
                  (keepAccepting_positiveClasses_not_isConstrainRefused _ J
                  (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))))
            (StageClock.certifiedLength N j) ≤
          StageClock.lawStageExponent N law j := by
  exact ⟨(StageClock.lawStageExponent_transfer hN law).1, (StageClock.lawStageExponent_transfer hN
      law).2.1, (StageClock.lawStageExponent_transfer hN law).2.2, fun j J _ _ hf hlaw g hq =>
      Skeleton.flooredCertExponent_counterLaw_le_lawStageExponent hG hPp hPpos hPsub Pm
      hPm hN law j J hf hlaw g hq, fun j J _ _ hf hlaw g hq =>
      Skeleton.flooredCertExponent_maskedCounterLaw_le_lawStageExponent hPp hPpos hPsub Pm
      hPm hN law j J hf hlaw g hq⟩

/-- **E-V-20(b)** (V.20(b), with V.30). Run the sweep (V.D15) on a base, at any repeat measure.
Every stage law is a priced grammar — the pricing of `G^{𝒥_j}` at the stage share vector (V.30) — so
V.19 applies to it with no further hypothesis, and in interval form from any certified bracket of
its solved charges (II.34).

The interval form is II.34 applied to the priced grammar named here
(`le_flooredCertExponent_of_bracket` reads such bounds) and is not restated.
Reading: as `lawStageExponent_transfer_of_counterLaw`, with `law` the sweep's stage laws (`hlaw`) at
a repeat measure `R`, a budget `δ > 0` and a tolerance `η > 0`; `𝒥_j` is the stage's frontier, the
library `CappedRamp.truncationLevel RatioCap.size` of stage `j` against its history (at least `1`,
carried as a `NeZero` witness); "a priced grammar, the pricing of `G^{𝒥_j}` at the stage share
vector" is: the stage law is the forgetting image of the law of a class factor `f` on `G^{𝒥_j}` (a
member of `F_{𝒥_j}(P)`, `f > 0`), whose rows on the counter skeleton are a priced grammar's output
(`IsDrawnRows`), strictly positive and subcritical, on an admissible skeleton
(`IsAdmissibleSkeleton` at the fresh start), and the stage share vector `counterShares` at the
charge lifted by copying (every admissible charge of `G`, every positive start value) is a share
vector whose pricing is that law; or, at a fallback stage, the same on the counter skeleton masked
at the start to the factor's positive classes (`f ≥ 0`). These are V.19's hypotheses
(E-V-19(a),(b)), so V.19 applies with nothing added.

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1` are not read. -/
theorem ratioCap_stageLaws_counter_pricing {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (hlaw : law = CappedRamp.stageLaws CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R δ η N) :
    ∀ j : ℕ, ∃ J : ℕ, ∃ _ : NeZero J,
      J = CappedRamp.truncationLevel CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η
        (StageClock.earlierStages N law j) (StageClock.stageDrawCount N (N (j + 1)) j) ∧
      ((∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧
          (law j : Measure (G.Derivation s)) =
            ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) ∧
          IsAdmissibleSkeleton (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s)
              J))
              (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)) ∧
          IsDrawnRows (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J))
              (G.counterLaw
              s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsPositiveLaw
              (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsSubcriticalLaw
              (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
          ∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
            (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsShareVector
              (G.counterShares s J (nodeCounter_not_isConstrainRefused (hG s) J) ((G.nodeCounter
                  J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀) P f) ∧
            (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).chart
                ((G.nodeCounter
                J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)
                (G.counterShares s J (nodeCounter_not_isConstrainRefused (hG s) J)
                    ((G.nodeCounter
                    J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀) P f) =
              G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∨
        ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
          (law j : Measure (G.Derivation s)) =
            ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) ∧
          ∃ hs : ¬ ((G.nodeCounter J).keepAccepting (positiveClasses J f)).IsConstrainRefused s,
          IsAdmissibleSkeleton (G.maskedCounterSkeleton s J (positiveClasses J f) hs)
            (G.maskedCounterStart s J (positiveClasses J f) hs) ∧
          IsDrawnRows (G.maskedCounterSkeleton s J (positiveClasses J f) hs)
            (G.maskedCounterLaw s J (positiveClasses J f) hs P f) ∧
          (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsPositiveLaw
            (G.maskedCounterLaw s J (positiveClasses J f) hs P f) ∧
          (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsSubcriticalLaw
            (G.maskedCounterLaw s J (positiveClasses J f) hs P f) ∧
          ∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
            (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsShareVector
              (G.maskedCounterShares s J (positiveClasses J f) hs
                (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s hs γ γ₀)
                P f) ∧
            (G.maskedCounterSkeleton s J (positiveClasses J f) hs).chart
                (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s hs γ γ₀)
                (G.maskedCounterShares s J (positiveClasses J f) hs
                  (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s hs γ γ₀)
                  P f) =
              G.maskedCounterLaw s J (positiveClasses J f) hs P f) := by
  exact Skeleton.ratioCap_stageLaws_counter_pricing hG hPp hPpos hPsub s
    CappedRamp.RatioCap.size Pm hPm R hδ hη hN law hlaw

/-- **E-V-22, witness** (V.22). The exponent is carried by the non-rigid component's rows. On
`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`, the pricing of any share vector
at any charge whose output has rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`
(`a, b ∈ (0,1)`; the start row free) has pressure `𝒫(β) = max(β ln a, ln 2 + β ln(b/2))` (path
class, II.26(a)) and `β* = ln 2 / ln(2/b)`, independent of `a`: the rigid `{A}` never carries the
exponent.

Reading: the skeleton is `tiedBranchGrammar` (`S = 0`, `A = 1`, `B = 2`; production `0` of `A` is
`⟨A⟩`, productions `0`, `1` of `B` are `b₁⟨B⟩`, `b₂⟨B⟩`); "the pricing of a share vector `m` at a
charge `γ`" is `chart γ m` at a positive charge and a share vector (the rows are the pricing's
output, the start row whatever it prices to); `𝒫` is `Skeleton.pressure` from `S` (in `EReal`), at
every real `β`; `β*` is `discoveryExponent` from `S`. "The rigid `{A}`" is stated as the witness's
structure: the cyclic components are `{A}` and `{B}`, `{A}` rigid (II.D9, `Condensation.IsRigid`)
and `{B}` not; "never carries the exponent" is the conclusion's independence of `a`. -/
theorem witness_tiedBranchGrammar_discoveryExponent_eq :
    Condensation.cycComponents tiedBranchGrammar = {{1}, {2}} ∧ Condensation.IsRigid
        tiedBranchGrammar {1} ∧
    ¬ Condensation.IsRigid tiedBranchGrammar {2} ∧
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      ∀ γ m : tiedBranchGrammar.ProdFun, tiedBranchGrammar.IsPositiveCharge γ →
        tiedBranchGrammar.IsShareVector m →
        (∀ e : tiedBranchGrammar.Production 1,
          tiedBranchGrammar.chart γ m 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2,
          tiedBranchGrammar.chart γ m 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
          (∀ β : ℝ, tiedBranchGrammar.pressure (tiedBranchGrammar.chart γ m) 0 β =
            ((max (β * Real.log a) (Real.log 2 + β * Real.log (b / 2)) : ℝ) : EReal)) ∧
          tiedBranchGrammar.discoveryExponent (tiedBranchGrammar.chart γ m) 0 =
            Real.log 2 / Real.log (2 / b) := by
  exact TiedBranchExponent.tied_branch_exponent_witness

/-! #### V.24(c): a non-rigid reach alone does not suffice

Stated here rather than after `ae_tendsto_log_nodeCount` because it reads the witness skeleton
`tiedBranchGrammar`. -/

/-- **E-V-24(c), witness** (V.24(c), with V.22). A non-rigid reach alone does
not suffice. On V.22's grammar, at every base whose output rows have V.22's form with `a > b` — the
stay of the rigid component `{A}` outweighing the two stays of `B` together; the unit base among
them (`a = 1 − 1/√2 ≈ 0.293`, `b ≈ 0.225`) — almost every derivation of a length is `A`'s one
derivation (`P(B-derivation | n) ≤ C (b/a)^n`), and the budget forces the largest expected size `ℓ`
of the stage laws used up to `N` to satisfy `ℓ ≥ (1 − 5δ/4)² N/4 − O(1)` at every checkpoint
`N = N_{j+1}` (`δ < 4/5`; one constant for the base, `δ`, `ε_tr` and the clock): linear in the
count, as on a grammar with one derivation per length.

Reading: the skeleton is `tiedBranchGrammar` (`S = 0`, `A = 1`, `B = 2`; production `0` of `A` is
`⟨A⟩`, productions `0`, `1` of `B` are `b₁⟨B⟩`, `b₂⟨B⟩`); "a base whose output rows have V.22's form
with `a > b`" is a base (proper, strictly positive, subcritical rows `P`, every pricing output being
such) whose rows are V.22's, `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, the start
row free, with `b < a`; "the unit base among them" is: the unit base, the pricing
`chart unitCharge equalShares` (I.D18), is proper, strictly positive and subcritical and has rows of
that form with `a = 1 − 1/√2` and some `b ∈ (0, a)` (numerically `b ≈ 0.225`, not stated; only
`b < a` is claimed); "`A`'s one derivation" is: at most one derivation of each size never visits `B`
(`Derivation.visitCount 2 = 0`); "`P(B-derivation | n) ≤ C (b/a)^n`" is stated multiplied out,
`P(|τ| = n, τ visits B) ≤ C (b/a)^n P(|τ| = n)`, one `C` for all `n`; the budget clause is along the
sweep (`CappedRamp.stageLaws RatioCap.size` over a repeat measure `R`, `δ ∈ (0, 4/5)`, `η > 0`, any
clock with slack) at every checkpoint `N = N_{j+1}`, "the largest expected size of the stage laws
used up to `N` is at least `x`" read as: some law of a draw `i < N_{j+1}` has expected size
(`lawMeanSize`) at least `x`; `O(1)` is one constant `C` for the base, `δ`, `η` and the clock,
uniform in `j` and in the repeat measure (`∃ C` before `∀ R`). -/
theorem witness_tiedBranchGrammar_lawMeanSize_linear :
    (tiedBranchGrammar.IsProperLaw
        (tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares) ∧
      tiedBranchGrammar.IsPositiveLaw
        (tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares) ∧
      tiedBranchGrammar.IsSubcriticalLaw
        (tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares) ∧
      (∀ e : tiedBranchGrammar.Production 1,
        tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares 1 e =
          if e.val = 0 then 1 - 1 / Real.sqrt 2 else 1 / Real.sqrt 2) ∧
      ∃ b : ℝ, 0 < b ∧ b < 1 - 1 / Real.sqrt 2 ∧
        ∀ e : tiedBranchGrammar.Production 2,
          tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares 2 e =
            if e.val ≤ 1 then b / 2 else (1 - b) / 3) ∧
    (∀ n : ℕ, Nat.card {τ : tiedBranchGrammar.Derivation 0 //
        DerivationLaw.nodeCount τ = n ∧ τ.visitCount 2 = 0} ≤ 1) ∧
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → b < a →
      ∀ (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P),
        tiedBranchGrammar.IsPositiveLaw P → tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
      ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) = tiedBranchGrammar.derivationMeasure P hPp
            0 →
      (∃ C : ℝ, ∀ n : ℕ,
        (Pm : Measure (tiedBranchGrammar.Derivation 0))
            {τ | DerivationLaw.nodeCount τ = n ∧ 0 < τ.visitCount 2} ≤
          ENNReal.ofReal (C * (b / a) ^ n) *
            (Pm : Measure (tiedBranchGrammar.Derivation 0))
              {τ | DerivationLaw.nodeCount τ = n}) ∧
      ∀ δ : ℝ, 0 < δ → δ < 4 / 5 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∃ C : ℝ, ∀ R : RepeatMeasure (tiedBranchGrammar.Derivation 0),
          ∀ j : ℕ, ∃ i < N (j + 1),
            ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - C) ≤
              lawMeanSize tiedBranchGrammar 0
                (CappedRamp.stageLaws CappedRamp.RatioCap.size
                    Pm DerivationLaw.nodeCount R δ η N
                  (StageClock.stageOf N i)) := by
  exact CappedRamp.tied_branch_size_sweep_witness.imp_right fun h => h.imp_right fun h a b ha0
      ha1 hb0 hb1 hba P hPp hPpos hPsub hA hB Pm hPm => (h a b ha0 ha1 hb0 hb1 hba P hPp hPpos hPsub
      hA hB Pm hPm).imp_right fun h δ hδ hδ45 η hη N σ hN => (h δ hδ hδ45 η hη N σ hN).imp fun K hK
      R => hK CappedRamp.RatioCap.size R

/-- **E-V-31(a)** (V.31(a), with V.D13). For every run through `N` with stage
laws `μ_j` on `Der(s)` and draw counts `n_j`, with `⟨μ, μ'⟩ := Σ_τ μ(τ) μ'(τ)` the cross collision
mass (`⟨μ, μ⟩` is the collision probability of `μ`):
`𝔼[N − U(N)] ≤ 𝔼[coll_N] = Σ_j C(n_j, 2)⟨μ_j, μ_j⟩ + Σ_{i<j} n_i n_j ⟨μ_i, μ_j⟩`; repeats never
exceed collisions (II.13(c)).

Reading: a run is any checkpoint sequence `N` and any stage laws `law j` on `Der(s)` (V.D13), drawn
by the library product law `StageClock.sweepMeasure N law`; "through `N`" is through a count `M`;
`n_j` and the stages met are those of `StageClock.runDrawFamily N law M`; `𝔼[N − U(N)]` is its
`expectedRepeats` (the product formula; E-V-17's reading of `𝔼 U` under the run); `coll_M` is the
library `Draws.collisionCount` of the first `M` draws (`ProbabilityTheory.Occupancy.prefixSample`),
its expectation in `[0, ∞]`; `⟨μ, μ'⟩` is `Occupancy.crossCollisionMass`; "repeats never exceed
collisions" is pathwise: `M − U(M) ≤ coll_M` for every sequence of draws.

Widened: the slack-checkpoint hypothesis `hN` (and with it its slack `σ`) is not
read. -/
theorem expectedRepeats_le_lintegral_collisionCount {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (M : ℕ) :
    (StageClock.runDrawFamily N law M).expectedRepeats ≤
      ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ≥0∞)
        ∂StageClock.sweepMeasure N law ∧
    ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ≥0∞)
        ∂StageClock.sweepMeasure N law =
      ∑ k ∈ (StageClock.runDrawFamily N law M).stages,
          (((StageClock.runDrawFamily N law M).count k).choose 2 : ℝ≥0∞) *
            Occupancy.crossCollisionMass (law k : Measure (G.Derivation s))
              (law k : Measure (G.Derivation s)) +
        ∑ i ∈ (StageClock.runDrawFamily N law M).stages,
          ∑ k ∈ (StageClock.runDrawFamily N law M).stages.filter (fun k => i < k),
            ((StageClock.runDrawFamily N law M).count i : ℝ≥0∞) *
              ((StageClock.runDrawFamily N law M).count k : ℝ≥0∞) *
              Occupancy.crossCollisionMass (law i : Measure (G.Derivation s))
                (law k : Measure (G.Derivation s)) ∧
    ∀ ω : ℕ → G.Derivation s,
      (M : ℝ) - ProbabilityTheory.Occupancy.distinctCountUpto M ω ≤
        (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ) := by
  exact ⟨StageClock.runDrawFamily_expectedRepeats_le_lintegral_collisionCount N law M,
      StageClock.lintegral_collisionCount_sweepMeasure N law M,
      StageClock.sub_distinctCountUpto_le_collisionCount M⟩

/-- **E-V-31(b)** (V.31(b), with II.D8, II.11, II.24). For the family. For
`Q, Q' ∈ F(P)`, `⟨Q, Q'⟩ = Σ_n q_n q'_n S_n(2)/p_n²` with `S_n(2) = Σ_{|τ|=n} P(τ)²` the base's
stratum at order two; for members of `F_𝒥(P)` the classes `≥ 𝒥` merge into one term with
`Σ_{n ≥ 𝒥} S_n(2) = Y_2(s) − Σ_{n<𝒥} S_n(2)` (II.11); so along the sweep the bound of (a) is a
finite computation from the base's strata at orders one and two and the stage factors alone.

The sentence "so along the sweep the bound of (a) is a finite computation ..." is the consequence of
the two identities with (a) and is not a separate proposition.
Reading: any grammar `G`; the base's
rows `P` are proper and subcritical, with law `Pm` (strict positivity is not needed); `F(P)` is
`IsMember` over `truncatedSize nodeCount ⊤`, `F_𝒥(P)` over `truncatedSize nodeCount J`, `J : ℕ`;
`q_n`, `p_n` are the laws' masses of the length `n`, the saturated class `{|τ| ≥ 𝒥}`; `S_n(2)` is
`G.strataSum P s n 2`, `Y_2(s)` is `G.collisionProbability P s`; all in `[0, ∞]` (a class of zero
base mass contributes `0`).
Widened: productivity `hG`, preconditioning `hpre` and the
base's positivity `hPpos` are not read. -/
theorem crossCollisionMass_eq_strataSum_of_isMember {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) :
    (∀ Q Q' : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q →
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q' →
      Occupancy.crossCollisionMass Q Q' =
        ∑' n : ℕ, Q (DerivationLaw.nodeCount ⁻¹' {n}) *
          Q' (DerivationLaw.nodeCount ⁻¹' {n}) * G.strataSum P s n 2 /
            (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ^ 2) ∧
    (∀ J : ℕ, (∑' n : ℕ, if J ≤ n then G.strataSum P s n 2 else 0) =
      G.collisionProbability P s - ∑ n ∈ Finset.range J, G.strataSum P s n 2) ∧
    ∀ (J : ℕ) (Q Q' : Measure (G.Derivation s)),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q →
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q' →
      Occupancy.crossCollisionMass Q Q' =
        ∑ n ∈ Finset.range J, Q (DerivationLaw.nodeCount ⁻¹' {n}) *
            Q' (DerivationLaw.nodeCount ⁻¹' {n}) * G.strataSum P s n 2 /
              (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ^ 2 +
          Q {τ | J ≤ DerivationLaw.nodeCount τ} *
            Q' {τ | J ≤ DerivationLaw.nodeCount τ} *
            (G.collisionProbability P s - ∑ n ∈ Finset.range J, G.strataSum P s n 2) /
              (Pm : Measure (G.Derivation s)) {τ | J ≤ DerivationLaw.nodeCount τ} ^ 2 := by
  exact ⟨fun _ _ hQ hQ' => Skeleton.crossCollisionMass_eq_tsum_of_isMember G s hPp hPsub Pm
      hPm hQ hQ', Skeleton.tsum_strataSum_two_ge G s hPp hPsub, fun J _ _ hQ hQ' =>
      Skeleton.crossCollisionMass_eq_sum_range_of_isMember G s hPp hPsub Pm hPm J hQ hQ'⟩

/-- **E-V-31(c)** (V.31(c), with V.D15, II.17(a)). Hence a strength at which
the right side of (a) is at most `δN` meets the budget — pacing by the collision bound is a
certificate for the exact rule of V.D15 — and the exact `rep(N)` lies between `𝔼[coll_N]/N` from
above and `1 − N^{-1} Σ_τ min(1, Σ_j n_j μ_j(τ))` from below (II.17(a):
`1 − Π(1 − μ) ≤ min(1, Σ μ)`).

Reading: as `expectedRepeats_le_lintegral_collisionCount`, at a count `M ≥ 1` and a budget `δ > 0`;
the right side of (a) is the stated collision sum (bound as `coll` by `hcoll`); "meets the budget"
is `rep(M) ≤ δ` for the run's repeat fraction (`runDrawFamily ... repeatFraction`); the bracket is
in `ℝ`, `𝔼[coll_M]/M` read through that sum; "a strength at which" is any choice of the stage laws
(the ramp at a strength among them), so the statement is for every run.

Widened: the slack-checkpoint hypothesis `hN` (and with it its slack `σ`) and the
bound `hδ1 : δ < 1` are not read. -/
theorem run_repeatFraction_bracket {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (M : ℕ) (hM : 1 ≤ M)
    (δ : ℝ) (hδ : 0 < δ) (coll : ℝ≥0∞)
    (hcoll : coll =
      ∑ k ∈ (StageClock.runDrawFamily N law M).stages,
          (((StageClock.runDrawFamily N law M).count k).choose 2 : ℝ≥0∞) *
            Occupancy.crossCollisionMass (law k : Measure (G.Derivation s))
              (law k : Measure (G.Derivation s)) +
        ∑ i ∈ (StageClock.runDrawFamily N law M).stages,
          ∑ k ∈ (StageClock.runDrawFamily N law M).stages.filter (fun k => i < k),
            ((StageClock.runDrawFamily N law M).count i : ℝ≥0∞) *
              ((StageClock.runDrawFamily N law M).count k : ℝ≥0∞) *
              Occupancy.crossCollisionMass (law i : Measure (G.Derivation s))
                (law k : Measure (G.Derivation s))) :
    (coll ≤ ENNReal.ofReal (δ * M) → (StageClock.runDrawFamily N law M).repeatFraction ≤ δ) ∧
    (StageClock.runDrawFamily N law M).repeatFraction ≤ coll.toReal / M ∧
    1 - (∑' τ : G.Derivation s, min 1
        (∑ k ∈ (StageClock.runDrawFamily N law M).stages,
          ((StageClock.runDrawFamily N law M).count k : ℝ≥0∞) *
            (law k : Measure (G.Derivation s)) {τ})).toReal / M ≤
      (StageClock.runDrawFamily N law M).repeatFraction := by
  exact StageClock.run_repeatFraction_bracket N law M hM δ hδ.le coll hcoll

open Ramp StageClock in
/-- **E-V-31(c), the two measures** (V.31(c), V.D13(c)). Both instances are
repeat measures. The exact measure `ℛ(N; Q) := rep(N; Q)` reads the expected repeat fraction, with
per-derivation gradient `ℛ′_τ(q) = 1 − Π_{i<j} (1 − μ_i(τ))^{n_i} (1 − q)^{n_j − 1}` and gradient
bound `Λ = 1`. The collision measure `ℛ(N; Q) := 𝔼[coll_N]/N`, `Q` the law of stage `j`, reads
the expected coinciding pairs per draw; its stage part is
`Σ_τ [Σ_{i<j} n_i μ_i(τ) Q(τ) + ((n_j − 1)/2) Q(τ)²] = Σ_{i<j} n_i ⟨μ_i, Q⟩ + ((n_j − 1)/2)⟨Q, Q⟩`,
separable and convex, with gradient `Σ_{i<j} n_i μ_i(τ) + (n_j − 1) q` (so (M4) and (M5) hold with
equality) at most `Λ = N − 1`.

Reading: a run is any stage laws `law j` on `Der(s)` and checkpoints `N` (no slack is needed);
"through `N`" is the first `M ≥ 1` draws, `StageClock.runDrawFamily N law M`, read by `runReading`;
stage `j`'s history is `StageClock.earlierStages N law j` and `n_j` is any stage size `m` (the run's
`stageDrawCount` among them); a candidate `Q` is a probability law, `ℛ(N; Q)` is `reading hist Q m`;
"is a repeat measure" is the instance (`exactMeasure`, `collisionMeasure` are `RepeatMeasure`s,
whose fields carry (M1)–(M6), the stage part's growth with the history and with `n_j` among them);
`Π_{i<j} (1 − μ_i(τ))^{n_i}` is the history's `missProb τ`; `𝔼[coll_N]` is `expectedCollisions`
(E-V-31(a)'s sum); `⟨μ, μ'⟩` is `Occupancy.crossCollisionMass`. `n_j − 1` is truncated at `0`, so
`Λ` is the history's draws plus `m − 1` (the history's draws at `m = 0`, where `N − 1` would be
false) and `N − 1` at `m ≥ 1`. The exact reading is asked at `m ≥ 1` (at `m = 0` with no history
both sides are junk). -/
theorem exactMeasure_and_collisionMeasure_runReading {V : Type*} [Fintype V] (G : Skeleton V) (s :
    V)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (N : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M) :
    (exactMeasure : RepeatMeasure (G.Derivation s)).runReading (runDrawFamily N law M) =
        (runDrawFamily N law M).repeatFraction ∧
    (collisionMeasure : RepeatMeasure (G.Derivation s)).runReading (runDrawFamily N law M) =
        (runDrawFamily N law M).expectedCollisions.toReal / M ∧
    (∀ (j m : ℕ) (Q : ProbabilityMeasure (G.Derivation s)),
      (1 ≤ m →
        (exactMeasure : RepeatMeasure (G.Derivation s)).reading (earlierStages N law j) Q m =
          ((earlierStages N law j).extend Q m).repeatFraction) ∧
      (collisionMeasure : RepeatMeasure (G.Derivation s)).reading (earlierStages N law j) Q m =
        ((earlierStages N law j).expectedCollisions.toReal +
            m * ∑ i : Fin j, ((earlierStages N law j).count i : ℝ) *
              (Occupancy.crossCollisionMass (law i : Measure (G.Derivation s)) Q).toReal +
            (m.choose 2 : ℝ) * (Occupancy.crossCollisionMass (Q : Measure (G.Derivation s))
              Q).toReal) / ((earlierStages N law j).drawCount + m) ∧
      (collisionMeasure : RepeatMeasure (G.Derivation s)).stagePart (earlierStages N law j) m Q =
        ∑ i : Fin j, ((earlierStages N law j).count i : ℝ) *
            (Occupancy.crossCollisionMass (law i : Measure (G.Derivation s)) Q).toReal +
          ((m - 1 : ℕ) : ℝ) * (Occupancy.crossCollisionMass (Q : Measure (G.Derivation s))
            Q).toReal / 2) ∧
    ∀ (j m : ℕ) (τ : G.Derivation s) (q : ℝ),
      (exactMeasure : RepeatMeasure (G.Derivation s)).grad (earlierStages N law j) m τ q =
        1 - ((earlierStages N law j).missProb τ).toReal * (1 - q) ^ (m - 1) ∧
      (collisionMeasure : RepeatMeasure (G.Derivation s)).grad (earlierStages N law j) m τ q =
        ∑ i : Fin j, ((earlierStages N law j).count i : ℝ) *
            ((law i : Measure (G.Derivation s)) {τ}).toReal +
          ((m - 1 : ℕ) : ℝ) * q ∧
      (exactMeasure : RepeatMeasure (G.Derivation s)).bound (earlierStages N law j) m = 1 ∧
      (collisionMeasure : RepeatMeasure (G.Derivation s)).bound (earlierStages N law j) m =
        (earlierStages N law j).drawCount + ((m - 1 : ℕ) : ℝ) ∧
      (1 ≤ m →
        (collisionMeasure : RepeatMeasure (G.Derivation s)).bound (earlierStages N law j) m =
          (((earlierStages N law j).drawCount + m - 1 : ℕ) : ℝ)) := by
  exact ⟨runReading_exactMeasure
      (ne_of_eq_of_ne (drawCount_runDrawFamily N law M) (Nat.pos_iff_ne_zero.1 hM)),
    runReading_collisionMeasure_runDrawFamily N law M,
    fun j m Q => ⟨fun hm => reading_exactMeasure (earlierStages N law j)
        (Q : Measure (G.Derivation s))
        (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _))),
      reading_collisionMeasure (F := earlierStages N law j) (fun k _ => (law k).2)
        (Q : Measure (G.Derivation s)) m,
      stagePart_collisionMeasure (F := earlierStages N law j) (fun k _ => (law k).2) m
        (Q : Measure (G.Derivation s))⟩,
    fun j m τ q => ⟨grad_exactMeasure (earlierStages N law j) m τ q,
      grad_collisionMeasure (earlierStages N law j) m τ q,
      bound_exactMeasure (earlierStages N law j) m,
      bound_collisionMeasure (earlierStages N law j) m,
      fun hm => bound_collisionMeasure_of_one_le (earlierStages N law j) hm⟩⟩

open Ramp StageClock in
/-- **E-V-31(c), the sandwich** (V.D13(b), V.31(c)). Every repeat measure lies
between the two instances: `rep(N; Q) ≤ ℛ(N; Q) ≤ 𝔼[coll_N]/N` at every stage and every candidate
`Q`, and on every run `rep(N) ≤ ℛ(N) ≤ 𝔼[coll_N]/N`; by (M4) and (M5) every gradient is at most
the collision measure's, `ℛ′_τ(q) ≤ Σ_{i<j} n_i μ_i(τ) + (n_j − 1) q` on `[0, 1]`.

Reading: as `exactMeasure_and_collisionMeasure_runReading`; `ℛ` is any `R : RepeatMeasure
(G.Derivation s)`; the run's reading is `runReading` of the first `M` draws (both sides junk `0` at
`M = 0`); the stage readings are against the history `StageClock.earlierStages N law j` with a
probability law `Q` and any stage size `m`; `rep` and `𝔼[coll_N]/N` are the readings of
`exactMeasure` and `collisionMeasure` (identified with the repeat fraction and the coinciding pairs
per draw by `exactMeasure_and_collisionMeasure_runReading`). -/
theorem repeatMeasure_sandwich {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (R : RepeatMeasure (G.Derivation s)) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (N : ℕ → ℕ) (M : ℕ) :
    (exactMeasure : RepeatMeasure (G.Derivation s)).runReading (runDrawFamily N law M) ≤
        R.runReading (runDrawFamily N law M) ∧
    R.runReading (runDrawFamily N law M) ≤
        (collisionMeasure : RepeatMeasure (G.Derivation s)).runReading (runDrawFamily N law M) ∧
    (∀ (j m : ℕ) (Q : ProbabilityMeasure (G.Derivation s)),
      (exactMeasure : RepeatMeasure (G.Derivation s)).reading (earlierStages N law j) Q m ≤
          R.reading (earlierStages N law j) Q m ∧
        R.reading (earlierStages N law j) Q m ≤
          (collisionMeasure : RepeatMeasure (G.Derivation s)).reading (earlierStages N law j)
            Q m) ∧
    ∀ (j m : ℕ) (τ : G.Derivation s) (q : ℝ), 0 ≤ q → q ≤ 1 →
      R.grad (earlierStages N law j) m τ q ≤
        (collisionMeasure : RepeatMeasure (G.Derivation s)).grad (earlierStages N law j) m τ
          q := by
  exact ⟨(run_sandwich R law N M).1, (run_sandwich R law N M).2.1,
    fun j m Q => reading_sandwich R (F := earlierStages N law j) (fun k _ => (law k).2)
      (Q : Measure (G.Derivation s)) m, (run_sandwich R law N M).2.2⟩

/-- **Witness skeleton of V.31(d)** (local to this file): one rule `S = 0`; `S → a | b | c`
(productions
`0`, `1`, `2`, no references). -/
abbrev exactRepeatGrammar : Skeleton (Fin 1) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

open StageClock in
/-- **E-V-31(d)** (V.31 (d)). The exact fraction. `𝔼 U(N) = Σ_τ [1 − Π_j (1 − μ_j(τ))^{n_j}]`
and `rep(N) = 1 − 𝔼 U(N)/N`: a sum over derivations, not a function of the base's strata at orders
one and two. Witness: one rule `S → a | b | c` with output rows `(1/2, 1/4, 1/4)` and
`(1/6, 5/12, 5/12)` (pricing outputs, I.21) has the same strata at orders one and two
(`Σ P² = 3/8` in both) and different `𝔼 U(3)` under three draws from the one law
(`3 − 3 Σ P² + Σ P³`, with `Σ P³ = 5/32` against `43/288`).

Reading: (i) a run is any checkpoints `N` and stage laws `law j` on `Der(s)`, drawn by the library
product law `StageClock.sweepMeasure N law` (as `expectedRepeats_le_lintegral_collisionCount`; no
slack is read); "through `N`" is the first `M` draws; `U(M)` is `Occupancy.distinctCount` of
`ProbabilityTheory.Occupancy.prefixSample M ω`
(`distinctCountUpto M ω` in `ℝ`), its expectation in `[0, ∞]`; the stages met and `n_j` are those
of `runDrawFamily N law M`; `rep(M)` is its `repeatFraction` (junk `1` at `M = 0` on both sides).
(ii) the skeleton is `exactRepeatGrammar`; a row of it is the pricing output of some share vector at
some charge exactly when it is proper, strictly positive and subcritical (I.21, as in
`agreeWithinSizes_of_reach`), and the first conjunct says both stated rows are; the strata are
`strataSum P 0 n β` at `β ∈ {1, 2}` and every size `n`; "three draws from the one law" is the draw
family of one stage of three draws from the derivation law, its `expectedDistinct` (`𝔼 U(3)` by
`Occupancy.lintegral_distinctCount`); `65/32 = 3 − 9/8 + 5/32` and `583/288 = 3 − 9/8 + 43/288`. -/
theorem lintegral_distinctCount_sweepMeasure_eq_tsum {V : Type*} [Fintype V] (G : Skeleton V) (s :
    V)
    (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure (G.Derivation s)) (M : ℕ) :
    (∫⁻ ω, (Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample M ω) : ℝ≥0∞)
        ∂sweepMeasure N law =
      ∑' τ : G.Derivation s, (1 - ∏ k ∈ (runDrawFamily N law M).stages,
        (1 - (law k : Measure (G.Derivation s)) {τ}) ^ (runDrawFamily N law M).count k) ∧
    (runDrawFamily N law M).repeatFraction =
      1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ω ∂sweepMeasure N law) / M) ∧
    (∀ P : exactRepeatGrammar.ProdFun,
      ((∀ e, P 0 e = ![1 / 2, 1 / 4, 1 / 4] e) ∨ (∀ e, P 0 e = ![1 / 6, 5 / 12, 5 / 12] e)) →
        exactRepeatGrammar.IsProperLaw P ∧ exactRepeatGrammar.IsPositiveLaw P ∧
          exactRepeatGrammar.IsSubcriticalLaw P) ∧
    ∀ (P Q : exactRepeatGrammar.ProdFun) (hPp : exactRepeatGrammar.IsProperLaw P)
      (hQp : exactRepeatGrammar.IsProperLaw Q),
      (∀ e, P 0 e = ![1 / 2, 1 / 4, 1 / 4] e) → (∀ e, Q 0 e = ![1 / 6, 5 / 12, 5 / 12] e) →
      (∀ n : ℕ, ∀ β ∈ ({1, 2} : Set ℝ),
        exactRepeatGrammar.strataSum P 0 n β = exactRepeatGrammar.strataSum Q 0 n β) ∧
      (⟨{0}, fun _ => exactRepeatGrammar.derivationMeasure P hPp 0, fun _ => 3⟩ :
          Occupancy.DrawFamily (exactRepeatGrammar.Derivation 0) ℕ).expectedDistinct =
        ENNReal.ofReal (65 / 32) ∧
      (⟨{0}, fun _ => exactRepeatGrammar.derivationMeasure Q hQp 0, fun _ => 3⟩ :
          Occupancy.DrawFamily (exactRepeatGrammar.Derivation 0) ℕ).expectedDistinct =
        ENNReal.ofReal (583 / 288) ∧
      ENNReal.ofReal (65 / 32) ≠ ENNReal.ofReal (583 / 288) := by
  exact ⟨⟨lintegral_distinctCount_prefix_sweepMeasure N law M,
    repeatFraction_runDrawFamily N law M⟩,
    ExactRepeatWitness.rows_isProperLaw_isPositiveLaw_isSubcriticalLaw,
    ExactRepeatWitness.strataSum_eq_and_expectedDistinct_ne⟩

section ImageRepeats

/-! #### V.31(e) — repeats read on an image -/

/-- **E-V-31(e), the count run by run** (V.31(e), "Run by run `D^φ_N ≤ U(N)`, as in II.54(a)").
Send every draw through a fixed map `φ` into any set: along every sequence of draws, the number
`D^φ_N` of distinct images among the first `N` draws is at most the number `U(N)` of distinct
outcomes among them.

Reading: the outcomes are any type `T`, the images any type `Y`, the map any `φ : T → Y`; a sequence
of draws is `ω : ℕ → T` (every sequence, so every run's draws); `U(N)` is
`ProbabilityTheory.Occupancy.distinctCountUpto N ω`, `D^φ_N` the same count of `φ ∘ ω`; "through
`N`" is through a count `M`.

Widened: the inequality holds for every sequence of draws, so no stage law, no
checkpoint and no countability of `T` is read. -/
theorem distinctCountUpto_comp_le {T Y : Type*} (φ : T → Y) (M : ℕ) (ω : ℕ → T) :
    ProbabilityTheory.Occupancy.distinctCountUpto M (φ ∘ ω) ≤
      ProbabilityTheory.Occupancy.distinctCountUpto M ω := by
  exact ProbabilityTheory.Occupancy.distinctCountUpto_comp_le φ M ω

/-- **E-V-31(e), the floor** (V.31(e), "so the expected fraction of the first `N` draws whose image
repeats an earlier image, `1 − 𝔼 D^φ_N/N`, is at least `rep(N)`"). For every run whose stage laws
are any laws on a countable set and whose checkpoints are any sequence, and every map `φ` of the
draws into any set: `rep(N) ≤ 1 − 𝔼 D^φ_N/N`.

Reading: the outcomes are a countable type `T` with measurable singletons (a law on a countable
set); a run is any checkpoint sequence `N : ℕ → ℕ` (no slack) and any stage laws
`law : ℕ → ProbabilityMeasure T`, drawn by the library product law `StageClock.sweepMeasure N law`;
the map is any `φ : T → Y` into any type `Y` (no σ-algebra on `Y`: the image count is read under
the run's own law); "through `N`" is through a count `M`; `rep(M)` is the run's
`(StageClock.runDrawFamily N law M).repeatFraction`, which is `1 − 𝔼 U(M)/M` read on the outcomes
(`StageClock.repeatFraction_runDrawFamily`, as in `lintegral_distinctCount_sweepMeasure_eq_tsum`);
`𝔼 D^φ_M` is the integral of `ProbabilityTheory.Occupancy.distinctCountUpto M (φ ∘ ω)` under the run
(at `M = 0` both sides read the junk value `1`). -/
theorem repeatFraction_le_one_sub_integral_distinctCountUpto_comp {T Y : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T]
    [Countable T] (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (φ : T → Y) (M : ℕ) :
    (StageClock.runDrawFamily N law M).repeatFraction ≤
      1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M (φ ∘ ω)
        ∂StageClock.sweepMeasure N law) / M := by
  exact StageClock.repeatFraction_le_one_sub_integral_distinctCountUpto_comp N law φ M

/-- **E-V-31(e), over any stretch of draws** (V.31(e), "over any stretch of draws the expected
number of new images is at most the expected number of new outcomes, `𝔼 D^φ_b − 𝔼 D^φ_a ≤
𝔼 U(b) − 𝔼 U(a)` for `a ≤ b`"). For every run of (e) and every map `φ` of the draws into any set,
and every `a ≤ b`: `𝔼 D^φ_b − 𝔼 D^φ_a ≤ 𝔼 U(b) − 𝔼 U(a)`.

Reading: as `repeatFraction_le_one_sub_integral_distinctCountUpto_comp`; `𝔼 U(n)` is the integral of
`ProbabilityTheory.Occupancy.distinctCountUpto n ω` under the run, `𝔼 D^φ_n` that of the count of
`φ ∘ ω`; the stretch is the draws of index `a, …, b − 1`. -/
theorem integral_sub_distinctCountUpto_comp_le {T Y : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T]
    [Countable T] (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (φ : T → Y) (a b : ℕ)
    (hab : a ≤ b) :
    (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto b (φ ∘ ω) ∂StageClock.sweepMeasure N law) -
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto a (φ ∘ ω)
          ∂StageClock.sweepMeasure N law ≤
      (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto b ω ∂StageClock.sweepMeasure N law) -
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto a ω ∂StageClock.sweepMeasure N law := by
  exact StageClock.integral_sub_distinctCountUpto_comp_le N law φ hab

/-- **E-V-31(e), the ceiling at bounded fibres** (V.31(e), "If at most `K` points of positive mass
under some stage law share an image, then almost surely `U(N) ≤ K·D^φ_N`, and a run with
`rep(N) ≤ δ` has `1 − 𝔼 D^φ_N/N ≤ 1 − (1 − δ)/K`"). For every run of (e) and every map `φ` of the
draws into any set: if every image is shared by at most `K` points of positive mass under some
stage law, then almost surely `U(N) ≤ K·D^φ_N`, and every `δ` with `rep(N) ≤ δ` gives
`1 − 𝔼 D^φ_N/N ≤ 1 − (1 − δ)/K`.

Reading: as `repeatFraction_le_one_sub_integral_distinctCountUpto_comp`; "at most `K` points of
positive mass under some stage law share an image" is: for every `y`, the points `x` with `φ x = y`
and `law j {x} ≠ 0` for some `j` number at most `K` (`Set.encard`); "almost surely" is under the run
`StageClock.sweepMeasure N law`; `δ` is any real and `K` any natural number (at `K = 0` the right
side reads the junk value `1`). -/
theorem distinctCountUpto_ceiling_of_boundedFibers {T Y : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T]
    [Countable T] (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (φ : T → Y) (K : ℕ)
    (hK : ∀ y, (φ ⁻¹' {y} ∩ {x | ∃ j, (law j : Measure T) {x} ≠ 0}).encard ≤ K) (M : ℕ) :
    (∀ᵐ ω ∂StageClock.sweepMeasure N law,
      ProbabilityTheory.Occupancy.distinctCountUpto M ω ≤
        K * ProbabilityTheory.Occupancy.distinctCountUpto M (φ ∘ ω)) ∧
    ∀ δ : ℝ, (StageClock.runDrawFamily N law M).repeatFraction ≤ δ →
      1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M (φ ∘ ω)
          ∂StageClock.sweepMeasure N law) / M ≤ 1 - (1 - δ) / K := by
  exact ⟨StageClock.ae_distinctCountUpto_le_mul_comp N law φ K hK M, fun _ hδ =>
    StageClock.one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers N law φ K hK M hδ⟩

/-- **E-V-31(e), the ceiling at a reading within `δ`** (V.31(e), "so has a run of `N ≥ 1` draws
whose reading by a repeat measure (V.D13(b), read on the outcomes) is at most `δ`"). For every run
of (e), every map `φ` of the draws into any set whose images are each shared by at most `K` points
of positive mass under some stage law, every repeat measure on the outcomes, every `N ≥ 1` and
every `δ`: if the run's reading through `N` is at most `δ`, then
`1 − 𝔼 D^φ_N/N ≤ 1 − (1 − δ)/K`.

Reading: as `distinctCountUpto_ceiling_of_boundedFibers`; a repeat measure read on the outcomes is
any `R : RepeatMeasure T` (V.D13(b): the conditions (M1)–(M6) are its fields, over any outcome
type); the run's reading through `M` is `R.runReading (StageClock.runDrawFamily N law M)`. -/
theorem one_sub_integral_distinctCountUpto_comp_le_of_runReading_le {T Y : Type*} [MeasurableSpace
    T] [MeasurableSingletonClass T]
    [Countable T] (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (φ : T → Y) (K : ℕ)
    (hK : ∀ y, (φ ⁻¹' {y} ∩ {x | ∃ j, (law j : Measure T) {x} ≠ 0}).encard ≤ K)
    (R : RepeatMeasure T) (M : ℕ) (hM : 1 ≤ M) (δ : ℝ)
    (h : R.runReading (StageClock.runDrawFamily N law M) ≤ δ) :
    1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M (φ ∘ ω)
        ∂StageClock.sweepMeasure N law) / M ≤ 1 - (1 - δ) / K := by
  exact StageClock.one_sub_integral_distinctCountUpto_comp_le_of_runReading_le N law φ K hK R hM h

/-- **E-V-31(e), witness: the one-point map** (V.31(e), witness, "a map sending every draw to one
point has `1 − 𝔼 D^φ_N/N = 1 − 1/N` at every run and every `N ≥ 1`"). For every run and every
`N ≥ 1`, the map sending every draw to one point `y` has `1 − 𝔼 D^φ_N/N = 1 − 1/N`.

Reading: as `repeatFraction_le_one_sub_integral_distinctCountUpto_comp`; the one-point map is the
constant map `fun _ ↦ y` into any type.

Widened: the outcome type `T` need not be countable nor carry measurable
singletons (any measurable space). -/
theorem witness_imageRepeats_const_comp_distinctCountUpto {T Y : Type*} [MeasurableSpace T] (N : ℕ
    → ℕ)
    (law : ℕ → ProbabilityMeasure T) (y : Y) (M : ℕ) (hM : 1 ≤ M) :
    1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ((fun _ : T ↦ y) ∘ ω)
        ∂StageClock.sweepMeasure N law) / M = 1 - 1 / M := by
  exact ImageRepeatsWitness.one_sub_integral_distinctCountUpto_const_comp N law y hM

/-- **E-V-31(e), witness: the run with one draw per stage** (V.31(e), witness, "At the run with one
draw per stage, stage `j` drawing the point `j` surely, `rep(N) = 0` at every `N ≥ 1`"). At the run
on `ℕ` whose checkpoints are `j ↦ j` and whose stage `j` draws `j` surely: the draw of index `i`
belongs to stage `i`; almost surely the draws are `0, 1, 2, …` in turn; and `rep(N) = 0` at every
`N ≥ 1`.

Reading: the run is `StageClock.sweepMeasure (fun j ↦ j) ImageRepeatsWitness.diracLaw`, the stage
law `ImageRepeatsWitness.diracLaw j` being the Dirac law at `j` (by definition); "one draw per
stage" is `StageClock.stageOf (fun j ↦ j) i = i`; `rep(M)` is
`(StageClock.runDrawFamily (fun j ↦ j) ImageRepeatsWitness.diracLaw M).repeatFraction`. -/
theorem witness_diracLaw_repeatFraction_eq_zero :
    (∀ i, StageClock.stageOf (fun j ↦ j) i = i) ∧
    (∀ᵐ ω ∂StageClock.sweepMeasure (fun j ↦ j) ImageRepeatsWitness.diracLaw, ∀ i, ω i = i) ∧
    ∀ M : ℕ, 1 ≤ M →
      (StageClock.runDrawFamily (fun j ↦ j) ImageRepeatsWitness.diracLaw M).repeatFraction =
        0 := by
  exact ⟨ImageRepeatsWitness.stageOf_id, ImageRepeatsWitness.ae_eq_self,
    fun _ hM => ImageRepeatsWitness.repeatFraction_eq_zero hM⟩

/-- **E-V-31(e), witness: the bound on the fibres is needed** (V.31(e), witness, "there the
one-point map meets the bound on the fibres at no `K`"). At the run of
`witness_diracLaw_repeatFraction_eq_zero`, for every `K`, the one-point map does not have at most
`K` points of positive mass under some stage law in its fibre.

Reading: as `witness_diracLaw_repeatFraction_eq_zero` and
`distinctCountUpto_ceiling_of_boundedFibers`; the one point is `()` of `Unit`. -/
theorem witness_diracLaw_not_boundedFibers_const (K : ℕ) :
    ¬ ∀ y : Unit, ((fun _ : ℕ ↦ y) ⁻¹' {y} ∩
      {x | ∃ j, (ImageRepeatsWitness.diracLaw j : Measure ℕ) {x} ≠ 0}).encard ≤ K := by
  exact ImageRepeatsWitness.not_boundedFibers_const K

/-- **E-V-31(e), witness: the ceiling broken** (V.31(e), witness, "and breaks the ceiling at
`δ = 0` for every `1 ≤ K < N`"). At the run of `witness_diracLaw_repeatFraction_eq_zero` (where
`rep(N) = 0 ≤ 0`), for every `1 ≤ K < N` the one-point map has `1 − 𝔼 D^φ_N/N > 1 − (1 − 0)/K`.

Reading: as `witness_diracLaw_not_boundedFibers_const`; "breaks the ceiling" is the negation of the
ceiling's conclusion at `δ = 0`, whose hypothesis `rep(N) ≤ 0` holds by
`witness_diracLaw_repeatFraction_eq_zero`. -/
theorem witness_diracLaw_not_ceiling_const (K M : ℕ) (hK : 1 ≤ K) (hKM : K < M) :
    ¬ (1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ((fun _ : ℕ ↦ ()) ∘ ω)
        ∂StageClock.sweepMeasure (fun j ↦ j) ImageRepeatsWitness.diracLaw) / M ≤
      1 - (1 - 0) / K) := by
  exact ImageRepeatsWitness.not_ceiling_const hK hKM

/-- **E-V-31(e), witness: the ceiling attained** (V.31(e), witness, "while the map `x ↦ ⌊x/N⌋`,
whose fibres have at most `N` points, meets its hypotheses at `K = N`, `δ = 0` and attains
`1 − (1 − 0)/N` exactly"). At the run of `witness_diracLaw_repeatFraction_eq_zero` and every `N ≥
1`, the map `x ↦ ⌊x/N⌋` has at most `N` points in every fibre; at most `N` points of positive mass
under some stage law share an image; `rep(N) ≤ 0`; and `1 − 𝔼 D^φ_N/N = 1 − (1 − 0)/N`.

Reading: as `witness_diracLaw_repeatFraction_eq_zero` and
`distinctCountUpto_ceiling_of_boundedFibers`; `⌊x/N⌋` is the natural division `x / M`; the first
conjunct counts whole fibres, the second the fibres' points of positive mass (the hypothesis of
`distinctCountUpto_ceiling_of_boundedFibers` at `K = M`), the third the hypothesis `rep(M) ≤ δ` at
`δ = 0`. -/
theorem witness_diracLaw_ceiling_attained (M : ℕ) (hM : 1 ≤ M) :
    (∀ y, ((fun x : ℕ ↦ x / M) ⁻¹' {y}).encard ≤ M) ∧
    (∀ y, ((fun x : ℕ ↦ x / M) ⁻¹' {y} ∩
      {x | ∃ j, (ImageRepeatsWitness.diracLaw j : Measure ℕ) {x} ≠ 0}).encard ≤ M) ∧
    (StageClock.runDrawFamily (fun j ↦ j) ImageRepeatsWitness.diracLaw M).repeatFraction ≤ 0 ∧
    1 - (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ((fun x : ℕ ↦ x / M) ∘ ω)
        ∂StageClock.sweepMeasure (fun j ↦ j) ImageRepeatsWitness.diracLaw) / M =
      1 - (1 - 0) / M := by
  exact ⟨fun y => ImageRepeatsWitness.encard_preimage_div_le hM y,
    ImageRepeatsWitness.ceiling_attained hM⟩

end ImageRepeats

end RampCounterEnumeration

/-! ### V.20(c), V.24(e)–(i), V.35: the budget across stages, the cost at every base,
the flat base's variational reading

V.20(c), V.24(e), (f), (g), (h), (i) and V.35, with V.D19 (the order-one gap `Skeleton.orderOneGap`
and the heavy mass `Skeleton.heavyMass`). Conventions as in the two sections above: an admissible
grammar is `G.Productive`, `G.IsPreconditioned s`; a base is proper, strictly positive, subcritical
rows `P` with law `Pm` (every full and cut base, I.21, I.22); the repeat measure is any
`R : RepeatMeasure` on `Der(s)` (V.D13(b)); the sweep is the one at the length-bound cap,
`CappedRamp.stageLaws RatioCap.size Pm nodeCount R δ η N` on a clock with slack, its strength
`sweepStrength`, its frontier `sweepFrontier` and the reading of a candidate `sweepReading`; the
flat law at `x` is named by its rows `G.sizeTiltRows G.unitCharge x` (the pricing output of their
chart-inverse share vector, E-I-29(b)). The strength itself can fall from one stage to the next
(`witness_selfLoopTailGrammar_strength_dip`); whether it is nondecreasing from some stage on is OPEN
and not stated.
-/

section BudgetAcrossStages

open scoped NNReal

/-- **The reading of stage `j` of the sweep with a candidate law** (an abbreviation of library
objects, local to this file): `ℛ(N_{j+1}; Q)`, the repeat measure's reading of the run through the
count `N (j + 1)` when stage `j` draws its `n_j` draws from `Q` against the sweep's history of the
earlier stages (`R.reading`), the sweep being `CappedRamp.stageLaws RatioCap.size`. -/
noncomputable abbrev sweepReading {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ)
    (Q : Measure (G.Derivation s)) : ℝ :=
  R.reading (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j) Q
    (StageClock.stageDrawCount N (N (j + 1)) j)

/-- **The least relative entropy at which stage `j`'s budget is met in `F_𝒥(P)`** (an abbreviation
of library objects, local to this file): the infimum, in `[0, ∞]`, of `KL(Q ‖ P)` over the members
`Q` of the `𝒥`-truncated family with `ℛ(N_{j+1}; Q) ≤ δ` (`sweepReading`) against the sweep's
history (`⊤` when none meets the budget). -/
noncomputable abbrev sweepLeastBudgetEntropy {V : Type*} [Fintype V] (G : Skeleton V)
    (s : V) (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (J : ℕ∞)
    (j : ℕ) : ℝ≥0∞ :=
  ⨅ (Q : Measure (G.Derivation s))
    (_ : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q ∧
      sweepReading G s Pm R δ η N j Q ≤ δ),
    InformationTheory.discreteRelEntropy Q (Pm : Measure (G.Derivation s))

/-- **E-V-20(c), the nesting** (V.20(c), with V.D13(b), V.D15, V.D9). The budget only gets harder,
on every productive grammar. At every `𝒥 ∈ ℕ ∪ {∞}` and every stage `j` with `λ_j > 0`, every member
of `F_𝒥(P)` that meets stage `j + 1`'s budget (`ℛ(N_{j+2}; Q) ≤ δ` against stage `j + 1`'s history)
meets the budget of stage `j` and of every stage before it: the measure's stage part does not
decrease as the history grows and the stage lengthens (`n_{j+1} ≥ n_j`, V.D9; (M6)) — at the exact
measure, a derivation's chance of being new per draw only falls.

Reading: a productive grammar, base, repeat measure, sweep (at a budget `δ > 0`) as in the section
conventions; `λ_j` is `sweepStrength` (the least strength at the frontier `𝒥_j`, in `[0, ∞]`);
`F_𝒥(P)` is `IsMember` over `truncatedSize nodeCount J`, `J : ℕ∞`; "meets stage `k`'s budget" is
`sweepReading … k Q ≤ δ` (stage `k`'s history is the sweep's own laws of the stages before `k`, its
draw count `n_k`, its count `N (k + 1)`). The part after the colon is the reason, not a further
claim.

Widened: preconditioning and the bound `δ < 1` are not read. No cyclic component need be reachable
from `s`, and an earlier stage may have missed its budget. The positive strength is needed
(`witness_chainTruncationGrammar_budget_not_nested`). -/
theorem stageLaws_budget_nested {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) (J : ℕ∞) (j : ℕ)
    (hlam : 0 < sweepStrength G s Pm R δ η N j) :
    ∀ Q : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q →
      sweepReading G s Pm R δ η N (j + 1) Q ≤ δ →
      ∀ k ≤ j, sweepReading G s Pm R δ η N k Q ≤ δ := by
  exact Skeleton.ratioCap_stageLaws_budget_nested hG hPp hPpos hPsub CappedRamp.RatioCap.size Pm
    hPm R hN hδ hη J j hlam

/-- **E-V-20(c), the least relative entropy** (V.20(c), with V.D15). On every
productive grammar, at every repeat measure, the least relative entropy from
the base at which the budget is met in `F_𝒥(P)` is nondecreasing in `j`, at every
`𝒥 ∈ ℕ ∪ {∞}`.

Reading: as `stageLaws_budget_nested`; "the least relative entropy at which the budget is met in
`F_𝒥(P)`" at stage `j` is `sweepLeastBudgetEntropy … J j` (an infimum in `[0, ∞]`, `⊤` when no
member meets the budget); nondecreasing is `Monotone` in `j`. It follows from the nesting at the
stages with `λ_j > 0`; at a stage with `λ_j = 0` the base meets the budget and the least relative
entropy is `0`, so it is stated at every stage.

Widened: preconditioning and the bound `δ < 1` are not read, and no cyclic component need be
reachable from `s`. -/
theorem monotone_sweepLeastBudgetEntropy {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) (J : ℕ∞) :
    Monotone (sweepLeastBudgetEntropy G s Pm R δ η N J) := by
  exact Skeleton.ratioCap_monotone_iInf_discreteRelEntropy_budget hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hN hδ hη J

/-- **E-V-20(c), the stage laws' relative entropy** (V.20(c), with V.D15, V.D16). On every
productive grammar, at every repeat measure and every stage `j` with `λ_{j+1} < ∞` (every stage,
where a cyclic component is reachable: `sweepStrength_ne_top`),
`KL(μ_{j+1} ‖ P) ≥ KL(μ_j ‖ P)` whenever `λ_j = 0` or `𝒥_{j+1} ≤ 𝒥_j`.

Reading: as `stageLaws_budget_nested`; `λ_{j+1} < ∞` is `sweepStrength … (j + 1) ≠ ⊤`; `μ_j` is
`CappedRamp.stageLaws RatioCap.size … j`, `𝒥_j` is
`sweepFrontier … j`, the relative entropy is `discreteRelEntropy` from the base's law, in
`[0, ∞]`.

Widened: preconditioning and the bound `δ < 1` are not read, and no cyclic component need be
reachable from `s`. The finite strength of the later stage is needed
(`witness_twoSizesGrammar_relEntropy_infinite_strength`). -/
theorem discreteRelEntropy_stageLaws_le_succ {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ j : ℕ, sweepStrength G s Pm R δ η N (j + 1) ≠ ⊤ →
      (sweepStrength G s Pm R δ η N j = 0 ∨
        sweepFrontier G s Pm R δ η N (j + 1) ≤ sweepFrontier G s Pm R δ η N j) →
      InformationTheory.discreteRelEntropy
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
        InformationTheory.discreteRelEntropy
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N (j + 1) :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) := by
  exact fun j hj => (Skeleton.ratioCap_discreteRelEntropy_stageLaws_le_succ_of_ne_top hG hPp hPpos
    hPsub CappedRamp.RatioCap.size Pm hPm R hN hδ hη j hj).2

/-- **The untruncated ramp of stage `j` at the stage's strength** (an abbreviation of library
objects, local to this file): `Q_{λ_j}`, the library `Ramp.truncatedProjection` onto the whole size
family (`J = ⊤`) against the sweep's history of the earlier stages, with the stage's draw count, at
the strength `λ_j` (`sweepStrength`, read in `ℝ≥0` by `toNNReal`, as the stage law itself reads it;
the statements reading this abbreviation state `λ_j ≠ ⊤`). -/
noncomputable abbrev sweepUntruncatedRamp {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) :
    ProbabilityMeasure (G.Derivation s) :=
  Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R
    (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j)
    (StageClock.stageDrawCount N (N (j + 1)) j) (sweepStrength G s Pm R δ η N j).toNNReal

/-- **Stage `j`'s Lagrangian** (an abbreviation of library objects, local to this file): `ℒ_j(Q) =
KL(Q ‖ P) + λ_j (N_{j+1}/n_j) ℛ(N_{j+1}; Q)`, the library `Ramp.lagrangian` (relative entropy plus
the strength times the per-draw reading `R.perDraw`, in `[0, ∞]`) against the sweep's history of the
earlier stages, with the stage's draw count, at the strength `λ_j` (`sweepStrength`, read by
`toNNReal`). -/
noncomputable abbrev sweepLagrangian {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ)
    (Q : Measure (G.Derivation s)) : ℝ≥0∞ :=
  Ramp.lagrangian (Pm : Measure (G.Derivation s)) R
    (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j)
    (StageClock.stageDrawCount N (N (j + 1)) j) (sweepStrength G s Pm R δ η N j).toNNReal Q

/-- **The frontier's certified tail staleness at stage `j`** (an abbreviation of library objects,
local to this file): `ς^c_{𝒥_j}(λ_j)`, the library sharp certificate `CappedRamp.sharpTailBound` at
the length-bound cap, against the sweep's history, with the stage's draw count, at the strength
`λ_j` (by `toNNReal`) and the level `𝒥_j` (`sweepFrontier`), in `[0, ∞]`. -/
noncomputable abbrev sweepTailCertificate {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) :
    ℝ≥0∞ :=
  CappedRamp.sharpTailBound CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R
    (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j)
    (StageClock.stageDrawCount N (N (j + 1)) j) (sweepStrength G s Pm R δ η N j).toNNReal
    (sweepFrontier G s Pm R δ η N j)

/-- **The truncation gap of stage `j` at the frontier's certified tail staleness** (an abbreviation
of library objects, local to this file): `gap_{𝒥_j}(λ_j, ς^c_{𝒥_j})`, the library
`CappedRamp.stageGap` at the length-bound cap, against the sweep's history, with the stage's draw
count, at the strength `λ_j` (by `toNNReal`), the level `𝒥_j` and the tail staleness
`sweepTailCertificate` (read by `toReal`; the statements reading this abbreviation state it finite).
-/
noncomputable abbrev sweepTruncationGap {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) : ℝ :=
  CappedRamp.stageGap CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R
    (StageClock.earlierStages N
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N) j)
    (StageClock.stageDrawCount N (N (j + 1)) j) (sweepStrength G s Pm R δ η N j).toNNReal
    (sweepFrontier G s Pm R δ η N j) (sweepTailCertificate G s Pm R δ η N j).toReal

/-- **E-V-20(c)′, the slack** (V.20(c)′, with V.D14, V.D15, V.D16, V.29(b), (c)). On every
productive grammar, at every base, every repeat measure, every `δ`, `ε_tr` and clock with slack, at
every stage `j` with `λ_{j+1} < ∞` (every stage, where a cyclic component is reachable:
`sweepStrength_ne_top`), `KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + ε_tr`: the relative entropy from the base
falls from one stage to the next by at most the truncation tolerance, across a rising frontier and
at a positive strength included.

Reading: as `discreteRelEntropy_stageLaws_le_succ`; `ε_tr` is `η`, the slack `ENNReal.ofReal η`
added in `[0, ∞]` to the relative entropy `discreteRelEntropy` of the stage law `μ_{j+1}` from the
base's law. This is the chain's end (the operational clause); its two links are
`isBudgetedSweep_discreteRelEntropy_le_add_excess` and `ratioCap_stageLaws_excess_le_stageGap`.

Widened: preconditioning and the bound `δ < 1` are not read, and no cyclic component need be
reachable from `s`. The finite strength of the later stage is needed
(`witness_twoSizesGrammar_relEntropy_infinite_strength`). -/
theorem ratioCap_stageLaws_discreteRelEntropy_le_succ_add {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ j : ℕ, sweepStrength G s Pm R δ η N (j + 1) ≠ ⊤ →
      InformationTheory.discreteRelEntropy
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
        InformationTheory.discreteRelEntropy
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N (j + 1) :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) +
          ENNReal.ofReal η := by
  exact fun j hj => (Skeleton.ratioCap_discreteRelEntropy_stageLaws_le_succ_of_ne_top hG hPp hPpos
    hPsub CappedRamp.RatioCap.size Pm hPm R hN hδ hη j hj).1

/-- **E-V-20(c)′, the slack: the gap link** (V.20(c)′, with V.D16, V.29(b), (c)). Whenever a cyclic
component is reachable from `s`, at every base, every repeat measure, every
`δ`, `ε_tr` and clock with slack, at every stage `j`, the truncation excess is at most the
truncation gap at the frontier's certified tail staleness, which is at most `ε_tr`:
`ℒ_j(μ_j) − ℒ_j(Q_{λ_j}) ≤ gap_{𝒥_j}(λ_j, ς^c_{𝒥_j}) ≤ ε_tr`.

Reading: as `discreteRelEntropy_stageLaws_le_succ`; `ℒ_j` is `sweepLagrangian … j` (V.D14, V.29:
relative entropy plus `λ_j` times the per-draw reading `(N_{j+1}/n_j) ℛ(N_{j+1}; ·)`), `μ_j` the
stage law, `Q_{λ_j}` the untruncated ramp at the stage's strength `sweepUntruncatedRamp … j`; the
excess `ℒ_j(μ_j) − ℒ_j(Q_{λ_j})` is the truncated difference in `[0, ∞]` (the untruncated ramp
minimises `ℒ_j` over a family containing `μ_j`, so nothing is truncated); `ς^c_{𝒥_j}` is
`sweepTailCertificate … j`, the gap `sweepTruncationGap … j` (real, entering the excess bound by
`ENNReal.ofReal`, as in the library gap theorem); `ε_tr` is `η`. The strength and the certificate,
read by `toNNReal` and `toReal` inside the abbreviations, are stated finite (first two conjuncts).
The last conjunct is the frontier rule (V.D16).

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1`
are not read. -/
theorem ratioCap_stageLaws_excess_le_stageGap {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∀ j : ℕ, sweepStrength G s Pm R δ η N j ≠ ⊤ ∧
      sweepTailCertificate G s Pm R δ η N j ≠ ⊤ ∧
      sweepLagrangian G s Pm R δ η N j
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) -
          sweepLagrangian G s Pm R δ η N j
            (sweepUntruncatedRamp G s Pm R δ η N j : Measure (G.Derivation s)) ≤
        ENNReal.ofReal (sweepTruncationGap G s Pm R δ η N j) ∧
      sweepTruncationGap G s Pm R δ η N j ≤ η := by
  exact Skeleton.ratioCap_stageLaws_excess_le_stageGap hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη

/-- **E-V-20(c)′, the slack: the excess at strength zero** (V.20(c), with V.D14, V.27(c)). Whenever
a cyclic component is reachable from `s`, at every base, every repeat measure, every `δ`, `ε_tr` and
clock with slack: at a stage `j` with `λ_j = 0` the excess `ℒ_j(μ_j) − ℒ_j(Q_{λ_j})` vanishes, the
stage law and the untruncated ramp being both the base.

Reading: as `ratioCap_stageLaws_excess_le_stageGap`; the strength is `sweepStrength`, in `[0, ∞]`.
The first two conjuncts identify the two laws, the next two give the value `0` of the Lagrangian at
each, the last is the excess. -/
theorem ratioCap_stageLaws_excess_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∀ j : ℕ, sweepStrength G s Pm R δ η N j = 0 →
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) = Pm ∧
      (sweepUntruncatedRamp G s Pm R δ η N j : Measure (G.Derivation s)) = Pm ∧
      sweepLagrangian G s Pm R δ η N j
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) = 0 ∧
      sweepLagrangian G s Pm R δ η N j
          (sweepUntruncatedRamp G s Pm R δ η N j : Measure (G.Derivation s)) = 0 ∧
      sweepLagrangian G s Pm R δ η N j
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) -
          sweepLagrangian G s Pm R δ η N j
            (sweepUntruncatedRamp G s Pm R δ η N j : Measure (G.Derivation s)) = 0 := by
  exact Skeleton.ratioCap_stageLaws_excess_eq_zero hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη

/-- **E-V-20(c)′, the slack: the excess link** (V.20(c)′, with V.D14, V.29).
Whenever a cyclic component is reachable from `s`, at every base, every repeat measure, every `δ`,
`ε_tr` and clock with slack, at every stage `j`,
`KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + [ℒ_j(μ_j) − ℒ_j(Q_{λ_j})]`: `μ_{j+1}` is a member of the
untruncated family that meets stage `j`'s budget, so the untruncated ramp's minimality gives
`ℒ_j(Q_{λ_j}) ≤ ℒ_j(μ_{j+1})`, and since `μ_j` sits on the budget while `μ_{j+1}` lies within it
the reading terms cancel.

Reading: as `ratioCap_stageLaws_excess_le_stageGap` (`ℒ_j` is `sweepLagrangian`, `Q_{λ_j}` is
`sweepUntruncatedRamp`, the excess the truncated difference in `[0, ∞]`); the relative entropy is
`discreteRelEntropy` from the base's law; the strength, read by `toNNReal` in the abbreviations, is
stated finite (first conjunct). The part after the colon is the route of the proof.

Widened: preconditioning `hpre` and the bound `hδ1 : δ < 1`
are not read. -/
theorem isBudgetedSweep_discreteRelEntropy_le_add_excess {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∀ j : ℕ, sweepStrength G s Pm R δ η N j ≠ ⊤ ∧
      InformationTheory.discreteRelEntropy
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
        InformationTheory.discreteRelEntropy
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N (j + 1) :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) +
          (sweepLagrangian G s Pm R δ η N j
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s)) -
            sweepLagrangian G s Pm R δ η N j
              (sweepUntruncatedRamp G s Pm R δ η N j : Measure (G.Derivation s))) := by
  exact fun j => CappedRamp.IsBudgetedSweep.discreteRelEntropy_le_add_excess
    (Skeleton.ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hN hδ hη) hN j

/-- **E-V-20(c), witness W-V.20: the strength dips** (V.20(c), with V.D13(b), V.D15, V.D16). The
strength itself is not monotone. On `S → e | ⟨T⟩`, `T → ⟨T⟩ | c` (a cyclic
component is reachable), at the base whose output rows are `(9/10, 1/10)` at `S` and `(1 − u, u)`
at `T`, `u = 10^{−30}` — a strictly positive subcritical law, so the pricing output of a share
vector at every positive charge (I.21) — at the exact measure with `δ = 1/20`, `ε_tr = 10^{−3}` and
the geometric clock from `N_0 = 1` (`N_1 = 3`, `N_2 = 9`): the frontier is `2` at stages `0` and
`1`, and `λ_0 > 8.23 > 6.63 > λ_1`, so `λ_1 < λ_0`.

Reading: the skeleton is `selfLoopTailGrammar` (`S = 0`, `T = 1`; production `0` of `S` is `e`, `1`
is `⟨T⟩`; production `0` of `T` is `⟨T⟩`, `1` is `c`; the same skeleton as V.25's first witness); "a
cyclic component is reachable" is `¬ Condensation.IsAcyclicBelow`; the base is named by its output
rows (the output of the chart), stated for every proper `P` with these rows, and the statement
asserts that such `P` is strictly positive, subcritical and, at every positive charge `γ`, the chart
image `chart γ m` of a share vector `m`; its law is the derivation measure of `P` from `S`; the
exact measure is `Ramp.exactMeasure`; the clock is `StageClock.geometricCheckpoints 1` (`⌈e·N_j⌉`:
`1, 3, 9, …`); the frontier is `sweepFrontier` and the strength `sweepStrength` (in `[0, ∞]`), at
the length-bound cap, as in `stageLaws_budget_nested`. The reason, which is not stated, is that a
heavy derivation only partly stale needs a large strength to fade, and less once its history has
made it stale. -/
theorem witness_selfLoopTailGrammar_strength_dip :
    ¬ Condensation.IsAcyclicBelow selfLoopTailGrammar 0 ∧
    ∀ (P : selfLoopTailGrammar.ProdFun) (hPp : selfLoopTailGrammar.IsProperLaw P),
      P 0 = ![9 / 10, 1 / 10] → P 1 = ![1 - 1 / 10 ^ 30, 1 / 10 ^ 30] →
      selfLoopTailGrammar.IsPositiveLaw P ∧ selfLoopTailGrammar.IsSubcriticalLaw P ∧
      (∀ γ : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsPositiveCharge γ →
        ∃ m : selfLoopTailGrammar.ProdFun, selfLoopTailGrammar.IsShareVector m ∧
          selfLoopTailGrammar.chart γ m = P) ∧
      ∀ Pm : ProbabilityMeasure (selfLoopTailGrammar.Derivation 0),
        (Pm : Measure (selfLoopTailGrammar.Derivation 0)) =
          selfLoopTailGrammar.derivationMeasure P hPp 0 →
        sweepFrontier selfLoopTailGrammar 0 Pm Ramp.exactMeasure (1 / 20) (1 / 1000)
            (StageClock.geometricCheckpoints 1) 0 = 2 ∧
        sweepFrontier selfLoopTailGrammar 0 Pm Ramp.exactMeasure (1 / 20) (1 / 1000)
            (StageClock.geometricCheckpoints 1) 1 = 2 ∧
        (823 / 100 : ℝ≥0∞) <
          sweepStrength selfLoopTailGrammar 0 Pm Ramp.exactMeasure (1 / 20) (1 / 1000)
            (StageClock.geometricCheckpoints 1) 0 ∧
        sweepStrength selfLoopTailGrammar 0 Pm Ramp.exactMeasure (1 / 20) (1 / 1000)
            (StageClock.geometricCheckpoints 1) 1 < 663 / 100 := by
  exact PricedGrammars.SelfLoopTailWitness.strength_dip

open scoped NNReal in
/-- **E-V-20(c), with a cyclic component reachable every strength is finite** (V.20(c), with V.D16,
V.28(d)): the hypothesis `λ_{j+1} < ∞` of `discreteRelEntropy_stageLaws_le_succ` holds at every
stage. -/
theorem sweepStrength_ne_top {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (j : ℕ) :
    sweepStrength G s Pm R δ η N j ≠ ⊤ := by
  exact Skeleton.ratioCap_stageStrength_ne_top hG hPp hPpos hPsub CappedRamp.RatioCap.size Pm hPm
    R hcyc hN hδ hη j

section StatementsV20

open Occupancy Ramp DerivationLaw ClassInvariantLaw
open scoped NNReal

/-- **Witness skeleton** (local to this file): rules `S = 0`, `T = 1`; `S → a | ⟨T⟩` (productions
`0`, `1`), `T → b`. -/
abbrev twoSizesGrammar : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 2 else 1)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by split_ifs <;> norm_num⟩⟩
  mult R p S := if R = 0 ∧ p.val = 1 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness skeleton** (local to this file): rules `S = 0`, `T = 1`, `U = 2`, `W = 3`;
`S → ⟨T⟩ | a₁ | … | a_K`, `T → ⟨U⟩ | b₁ | … | b_M`, `U → c₁⟨W⟩ᵏ | … | c_L⟨W⟩ᵏ`, `W → w` (productions
numbered in the order written): `K` derivations of size `1`, `M` of size `2`, `L` of size
`k + 3`. -/
abbrev threeSizesGrammar (K M L k : ℕ) [NeZero L] : Skeleton (Fin 4) where
  Production R := Fin (![K + 1, M + 1, L, 1] R)
  eFin _ := inferInstance
  nonempty R := by
    fin_cases R
    exacts [⟨⟨0, Nat.succ_pos K⟩⟩, ⟨⟨0, Nat.succ_pos M⟩⟩, ⟨⟨0, Nat.pos_of_neZero L⟩⟩,
      ⟨⟨0, one_pos⟩⟩]
  mult R p S := if R = 0 ∧ p.val = 0 ∧ S = 1 ∨ R = 1 ∧ p.val = 0 ∧ S = 2 then 1
    else if R = 2 ∧ S = 3 then k else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-20(c), witness: the finite strength of the later stage is needed.** (V.20(c)) On
`S → a | ⟨T⟩`, `T → b` at the base rows `(9/10, 1/10)`, under the exact measure, with the budget
`0.77785` and the geometric clock from `1` (stages of `3`, `6`, `16` draws), at every ratio cap and
every tolerance `0 < η ≤ 1/4`: the frontier is `3` at the stages `1` and `2`, the strength is
positive and finite at stage `1` and infinite at stage `2`, and the relative entropy of stage `1`'s
law exceeds that of stage `2`'s by more than the tolerance. At an infinite strength the stage draws
from the law of least reading, which here lies nearer the base. -/
theorem witness_twoSizesGrammar_relEntropy_infinite_strength :
    twoSizesGrammar.Productive ∧ twoSizesGrammar.IsPreconditioned 0 ∧
    ∀ (P : twoSizesGrammar.ProdFun) (hPp : twoSizesGrammar.IsProperLaw P), P 0 = ![9 / 10, 1 / 10] →
      twoSizesGrammar.IsPositiveLaw P ∧ twoSizesGrammar.IsSubcriticalLaw P ∧
      (∀ γ : twoSizesGrammar.ProdFun, twoSizesGrammar.IsPositiveCharge γ →
        ∃ m : twoSizesGrammar.ProdFun, twoSizesGrammar.IsShareVector m ∧ twoSizesGrammar.chart γ m
        = P) ∧
      ∀ Pm : ProbabilityMeasure (twoSizesGrammar.Derivation 0),
        (Pm : Measure (twoSizesGrammar.Derivation 0)) = twoSizesGrammar.derivationMeasure P hPp 0 →
        ∀ (C : CappedRamp.RatioCap.{0} (twoSizesGrammar.Derivation 0)) (η : ℝ), 0 < η → η ≤ 1 / 4 →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (77785 / 100000) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (77785 / 100000) η N law 1 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (77785 / 100000) η N law 1 ≠ ⊤ ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (77785 / 100000) η N law 2 = ⊤ ∧
          CappedRamp.stageFrontier C Pm nodeCount exactMeasure (77785 / 100000) η N law 1 = 3 ∧
          CappedRamp.stageFrontier C Pm nodeCount exactMeasure (77785 / 100000) η N law 2 = 3 ∧
          InformationTheory.discreteRelEntropy (law 2 : Measure (twoSizesGrammar.Derivation 0))
              (Pm : Measure (twoSizesGrammar.Derivation 0)) + ENNReal.ofReal η <
            InformationTheory.discreteRelEntropy (law 1 : Measure (twoSizesGrammar.Derivation 0))
              (Pm : Measure (twoSizesGrammar.Derivation 0)) := by
  exact PricedGrammars.TwoSizesSweepWitness.discreteRelEntropy_stageLaws_two_add_lt

/-- **E-V-20(c), witness: the budget sets are not nested from a stage of strength zero.** (V.20(c))
On `S → a⟨S⟩ | b` at the base rows `(99/100, 1/100)`, under the exact measure, with the budget `3/5`
and the geometric clock from `1`: stage `0` has strength zero, and one law, a member of the
truncated family at every level from `2` on, meets the budget of stage `1` and not that of stage
`0`. -/
theorem witness_chainTruncationGrammar_budget_not_nested :
    chainTruncationGrammar.Productive ∧ chainTruncationGrammar.IsPreconditioned 0 ∧
    ¬ Condensation.IsAcyclicBelow chainTruncationGrammar 0 ∧
    ∀ (P : chainTruncationGrammar.ProdFun) (hPp : chainTruncationGrammar.IsProperLaw P), P 0 = ![99
    / 100, 1 / 100] →
      chainTruncationGrammar.IsPositiveLaw P ∧ chainTruncationGrammar.IsSubcriticalLaw P ∧
      (∀ γ : chainTruncationGrammar.ProdFun, chainTruncationGrammar.IsPositiveCharge γ →
        ∃ m : chainTruncationGrammar.ProdFun, chainTruncationGrammar.IsShareVector m ∧
        chainTruncationGrammar.chart γ m = P) ∧
      ∀ Pm : ProbabilityMeasure (chainTruncationGrammar.Derivation 0),
        (Pm : Measure (chainTruncationGrammar.Derivation 0)) =
        chainTruncationGrammar.derivationMeasure P hPp 0 →
        ∀ (C : CappedRamp.RatioCap.{0} (chainTruncationGrammar.Derivation 0)) (η : ℝ), 0 ≤ η →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (3 / 5) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (3 / 5) η N law 0 = 0 ∧
          ∃ Q : Measure (chainTruncationGrammar.Derivation 0),
            (∀ J : ℕ, 2 ≤ J → IsMember (Pm : Measure (chainTruncationGrammar.Derivation 0))
              (truncatedSize nodeCount J) Q) ∧
            exactMeasure.reading (StageClock.earlierStages N law 1) Q
              (StageClock.stageDrawCount N (N (1 + 1)) 1) ≤ 3 / 5 ∧
            3 / 5 < exactMeasure.reading (StageClock.earlierStages N law 0) Q
              (StageClock.stageDrawCount N (N (0 + 1)) 0) := by
  exact PricedGrammars.ChainZeroStrengthWitness.budget_not_nested

/-- **E-V-20(c), witness: the relative entropy can fall where the frontier rises.** (V.20(c)) On the
three-size grammar with one derivation of size `1`, one of size `2` and `L ≥ 10⁶` of size `k + 3`,
`k ≥ 1`, at the base rows `(1 − p, p)`, `0 < p ≤ 10⁻¹²`, `(1/2, 1/2)` and the even row, under the
exact measure, with the budget `9/50`, the geometric clock from `1`, any ratio cap and every
tolerance from some value on: the stages `0` and `1` have positive finite strengths, the frontier is
`2` and then larger, and the relative entropy from the base falls by more than `1`. -/
theorem witness_threeSizesGrammar_relEntropy_falls (L k : ℕ) [NeZero L] (hL : 10 ^ 6 ≤ L)
    (hk : k ≠ 0) :
    (threeSizesGrammar 1 1 L k).Productive ∧ (threeSizesGrammar 1 1 L k).IsPreconditioned 0 ∧
    ∀ (p : ℝ), 0 < p → p ≤ 1 / 10 ^ 12 →
    ∀ (P : (threeSizesGrammar 1 1 L k).ProdFun) (hPp : (threeSizesGrammar 1 1 L k).IsProperLaw P),
      P 0 = ![1 - p, p] → P 1 = ![1 / 2, 1 / 2] → (∀ j, P 2 j = 1 / L) →
      (threeSizesGrammar 1 1 L k).IsPositiveLaw P ∧ (threeSizesGrammar 1 1 L k).IsSubcriticalLaw P ∧
      (∀ γ : (threeSizesGrammar 1 1 L k).ProdFun, (threeSizesGrammar 1 1 L k).IsPositiveCharge γ →
        ∃ m : (threeSizesGrammar 1 1 L k).ProdFun, (threeSizesGrammar 1 1 L k).IsShareVector m ∧
          (threeSizesGrammar 1 1 L k).chart γ m = P) ∧
      ∀ Pm : ProbabilityMeasure ((threeSizesGrammar 1 1 L k).Derivation 0),
        (Pm : Measure ((threeSizesGrammar 1 1 L k).Derivation 0)) =
          (threeSizesGrammar 1 1 L k).derivationMeasure P hPp 0 →
        ∀ C : CappedRamp.RatioCap.{0} ((threeSizesGrammar 1 1 L k).Derivation 0),
        ∃ η₀ : ℝ, 0 ≤ η₀ ∧ ∀ η, η₀ ≤ η →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (9 / 50) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 0 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 0 ≠ ⊤ ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 1 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 1 ≠ ⊤ ∧
          CappedRamp.stageFrontier C Pm nodeCount exactMeasure (9 / 50) η N law 0 = 2 ∧
          2 < CappedRamp.stageFrontier C Pm nodeCount exactMeasure (9 / 50) η N law 1 ∧
          InformationTheory.discreteRelEntropy
              (law 1 : Measure ((threeSizesGrammar 1 1 L k).Derivation 0))
              (Pm : Measure ((threeSizesGrammar 1 1 L k).Derivation 0)) + 1 <
            InformationTheory.discreteRelEntropy
              (law 0 : Measure ((threeSizesGrammar 1 1 L k).Derivation 0))
              (Pm : Measure ((threeSizesGrammar 1 1 L k).Derivation 0)) := by
  exact PricedGrammars.ThreeSizesEntropyFallWitness.discreteRelEntropy_stageLaws_one_add_one_lt L k
      hL hk

end StatementsV20

end BudgetAcrossStages

section CostEveryBase

/-- **Witness skeleton of V.24(i), one exit at `B`** (local to this file): rules `S = 0`, `A = 1`,
`B = 2`;
`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e` (productions numbered in the order
written): V.22's grammar with `B`'s exits reduced to one. -/
abbrev oneExitGrammar : Skeleton (Fin 3) where
  Production R := Fin (![2, 2, 3] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val = 0 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-24(e), the upper bounds** (V.24(e), (j), with V.D19, V.D13(b), V.D15, V.D16). At every
base with a positive order-one gap: let a cyclic component be reachable from
`s` and let the base's order-one gap be positive. Then along the sweep, at every repeat measure,
every stage law used up to `N` has strength, relative entropy from the base, frontier and expected
length `O(ln N)`. The constants depend on the base, the repeat measure, `δ` and `ε_tr` only.

The reason is `exists_spread_of_orderOneGap_pos`: some lengths of logarithmic size are spread, which
is all the budget needs.
Reading: a productive grammar, base, repeat measure and sweep as in the section conventions (every
base, full or cut); the order-one gap is `G.orderOneGap P s` (V.D19: `𝒫(1) − b_∞` of the base's
rows, a real number under a cyclic reach, `tendsto_asymptoticSlope`); "`O(ln N)` with constants
depending on the base, the repeat measure, `δ` and `ε_tr` only" as in
`size_flatBase_sweep_log_upper`: one `C > 0`, chosen after `R` and before the clock, such that for
every clock with slack, for all large counts `n`, every stage law used up to `n` has strength,
relative entropy, frontier and expected size at most `C ln n`; the sweep is the one at the
length-bound cap (`CappedRamp.RatioCap.size`, V.D16). The bound on the frontier holds at every
repeat measure and uses no bound on its gradient; it comes from the size bound `κ°_𝒥` of the cap.

Widened: the preconditioning hypothesis `hpre` is not read; the cyclic component reachable from `s`
is not assumed, a positive gap implying it. -/
theorem size_orderOneGap_sweep_log_upper {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hgap : 0 < G.orderOneGap P s)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        sweepStrength G s Pm R δ η N (StageClock.stageOf N i) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        (sweepFrontier G s Pm R δ η N (StageClock.stageOf N i) : ℝ) ≤ C * Real.log n ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i)) ≤
          ENNReal.ofReal (C * Real.log n) := by
  exact Skeleton.size_orderOneGap_sweep_log_upper hG hPp hPpos hPsub Pm hPm
    hgap R hδ hδ1 hη

/-- **E-V-24(e), a positive gap spreads the base** (V.24(e), with V.D19). Let a cyclic component be
reachable from `s` and let the base's order-one gap be positive. Then for every `X ≥ 1` some length
`n = O(ln X)` of positive base mass `p_n`, with `ln(1/p_n) = O(ln X)`, has every derivation at mass
at most `p_n/X`: along these lengths a derivation carries a vanishing share of its length.

Reading: base and gap as in `size_orderOneGap_sweep_log_upper`; "`O(ln X)`" is `a ln X + b` with
`a ≥ 0` and `b` chosen before `X`; the share is read multiplied out, `X · P{τ} ≤ p_n`. At
`X = 2N/δ` this is the length spread at the count of V.24(j).

Widened: the cyclic component reachable from `s` is not assumed, a positive gap implying it. -/
theorem exists_spread_of_orderOneGap_pos {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hgap : 0 < G.orderOneGap P s) :
    ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      -Real.log ((Pm : Measure (G.Derivation s))
        (DerivationLaw.nodeCount ⁻¹' {n})).toReal ≤ a * Real.log X + b ∧
      (n : ℝ) ≤ a * Real.log X + b := by
  exact Skeleton.exists_spread_of_orderOneGap_pos hG hPp hPpos hPsub hgap Pm hPm

/-- **E-V-24(j), the cap at a length spread at the count** (V.24(j), with V.D16, V.D13(b)). Let the
length `n` be spread at the count: each derivation of length `n` carries at most `δ/(2N)` of the
length's base mass `p_n > 0`. At every level `𝒥 > n`, every strength and every history,
`κ^cap_𝒥(λ) ≤ κ°_𝒥(λ)` and `ln κ°_𝒥(λ) ≤ ln(1/p_n) + λ(N − 1)δ/(2N)`. If the history meets the
budget `δ < 1`, the least strength at `𝒥` is finite and at most `2 ln(1/p_n)/δ + 1`, and there
`ln κ^cap_𝒥 ≤ 2 ln(1/p_n) + 1`.

Reading: `Pm` is a law on `Der(s)`, `p_n` its mass of `{|τ| = n}`; the history `hist` is any family
of probability laws, the stage draws `m ≥ 1` times and `N = N_hist + m`, so `N − 1` is
`N_hist + (m − 1)`; the history meets the budget when its run total `N_hist · ℛ` is at most
`δ N_hist` (at the empty history this holds). `κ^cap_𝒥` is `CappedRamp.RatioCap.size.cap`, `κ°_𝒥` is
`CappedRamp.sizeRatioBound`, the least strength `Ramp.leastStrength`, in `[0, ∞]`; the bounds on
logarithms are written as bounds by exponentials. The bounds read neither the gradient bound of the
repeat measure nor `κ_𝒥`.

Widened: `Pm` is any probability law, not only a base's. -/
theorem ratioCap_leastStrength_le_of_spread {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s)) (R : RepeatMeasure (G.Derivation s)) {ι : Type}
    (hist : Occupancy.DrawFamily (G.Derivation s) ι)
    (hhist : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k)) (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ : 0 < δ) (n J : ℕ) (hnJ : n < J)
    (hpn : (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0)
    (hspread : ∀ τ, DerivationLaw.nodeCount τ = n →
      ENNReal.ofReal (2 * (hist.drawCount + m) / δ) * (Pm : Measure (G.Derivation s)) {τ} ≤
        (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) :
    (∀ lam : NNReal,
      CappedRamp.RatioCap.size.cap Pm DerivationLaw.nodeCount R hist m lam J ≤
          CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R hist m lam J ∧
        CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R hist m lam J ≤
          ENNReal.ofReal (Real.exp
            (-Real.log ((Pm : Measure (G.Derivation s))
                (DerivationLaw.nodeCount ⁻¹' {n})).toReal +
              lam * (((hist.drawCount + (m - 1) : ℕ) : ℝ) /
                (2 * (hist.drawCount + m) / δ))))) ∧
    (δ < 1 → R.total hist ≤ δ * hist.drawCount →
      Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist m δ ≠ ⊤ ∧
      (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist m δ).toReal ≤
        2 * -Real.log ((Pm : Measure (G.Derivation s))
          (DerivationLaw.nodeCount ⁻¹' {n})).toReal / δ + 1 ∧
      CappedRamp.RatioCap.size.cap Pm DerivationLaw.nodeCount R hist m
          (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist m δ).toNNReal J ≤
        ENNReal.ofReal (Real.exp (2 * -Real.log ((Pm : Measure (G.Derivation s))
          (DerivationLaw.nodeCount ⁻¹' {n})).toReal + 1))) := by
  exact CappedRamp.size_cap_leastStrength_le_of_spread Pm DerivationLaw.nodeCount R hhist hm hδ hpn
    hspread hnJ

/-- **E-V-24(e), the node count** (V.24(e), with V.17(b)). At every base with a
cyclic component reachable from `s` and a positive order-one gap, along the sweep at every repeat
measure the expected number of nodes generated through `N` is `Θ(N ln N)` while
`𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`: logarithmically many nodes per new derivation. The constants depend
on the base, the repeat measure, `δ` and `ε_tr` only.

Reading: as `size_orderOneGap_sweep_log_upper`; the nodes, their expectation under the run and
`Θ(N ln N)` as in `ratioCap_flatBase_sweep_nodes` (`c, C > 0` chosen after `R` and before the clock,
for all large `n`); "`𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`" is stated at every `n ≥ N_1` in the form of
E-V-17(b) (there at every base with a cyclic reach); "logarithmically many nodes per new derivation"
is the quotient of the two and is not a separate proposition. The lower half of `Θ` needs no gap
(the floor of V.24(f), `ratioCap_sweep_log_lower`).

Widened: the preconditioning hypothesis `hpre` is not read; the cyclic component reachable from `s`
is not assumed, a positive gap implying it. -/
theorem ratioCap_orderOneGap_sweep_nodes {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hgap : 0 < G.orderOneGap P s)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N) := by
  exact Skeleton.ratioCap_orderOneGap_sweep_nodes hG hPp hPpos hPsub Pm hPm
    hgap CappedRamp.RatioCap.size R hδ hδ1 hη

/-- **E-V-24(f)** (V.24(f)). The floor at every base. At every base with a
cyclic component reachable from `s`, at every repeat measure (by (M1), V.D13(b), and V.17(b)), the
stage law in force at count `N` has expected size at least `c ln N`.

Reading: a productive grammar, base, repeat measure and sweep as in the section conventions (every
base, full or cut; no gap assumed); "the stage law in force at count `N`" is the law of the draw of
index `n` (`StageClock.stageOf N n`), as `ratioCap_flatBase_sweep_log_lower` reads it; `c > 0` is
chosen before the clock (after the base, the repeat measure, `δ` and `η`, as in V.24(b)), the bound
holding for all large `n` with a threshold that may depend on the clock.

Widened: preconditioning is not assumed. -/
theorem ratioCap_sweep_log_lower {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * Real.log n) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N n)) := by
  exact Skeleton.ratioCap_sweep_log_lower hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hδ hδ1 hη

/-- **E-V-24(g)** (V.24(g), with I.D18, II.D8, II.16(a)). The flat family. At
the flat law at every parameter `x` below the singular point the order-one gap is the grammar's
census growth when a cyclic component is reachable, positive exactly when a non-rigid cyclic
component is reachable; and the flat law is a base there (proper, strictly positive, subcritical).

The sentence "so (e) holds at every such `x`, the flat base (b) being `x = x_U`" is V.24(e)
applied at the flat law, whose base hypotheses the third conjunct supplies; it is not restated.
Reading: admissible grammar as in the section conventions; the flat law at `x ∈ (0, x_G)` is named
by its rows `G.sizeTiltRows G.unitCharge x` (`x_G = G.sizeWall G.unitCharge s`, as
`map_unrank_uniform_eq_cond_sizeTiltRows` reads it); its order-one gap is `orderOneGap` of these
rows; "the grammar's census growth" is `censusGrowth` (II.D8, `𝒫(0)`, in `EReal`) read at the same
rows, which are strictly positive, so it counts derivations and does not read `x`; the gap and the
census growth are compared in `EReal`. The equality assumes a cyclic component reachable from `s`:
without one the gap `−∞ − (−∞)` has no value (V.D19 reads II.D8's pressure, `⊥` on an acyclic reach)
and the library `orderOneGap` reads a junk `0` there; the other conjuncts need no such hypothesis.
"A non-rigid cyclic component reachable" is as in `size_flatBase_sweep_log_upper`. -/
theorem sizeTiltRows_orderOneGap_censusGrowth {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (x : ℝ) (hx : 0 < x) (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) :
    (¬ Condensation.IsAcyclicBelow G s →
      (G.orderOneGap (G.sizeTiltRows G.unitCharge x) s : EReal) =
        G.censusGrowth (G.sizeTiltRows G.unitCharge x) s) ∧
      (0 < G.orderOneGap (G.sizeTiltRows G.unitCharge x) s ↔
        ∃ C ∈ Condensation.cycComponents G, ReachesSet G s C ∧ ¬ Condensation.IsRigid G C) ∧
      G.IsProperLaw (G.sizeTiltRows G.unitCharge x) ∧
      G.IsPositiveLaw (G.sizeTiltRows G.unitCharge x) ∧
      G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x) := by
  exact ⟨fun hcyc =>
        orderOneGap_sizeTiltRows_unitCharge_eq_censusGrowth hG hpre hx hxw hcyc,
      orderOneGap_sizeTiltRows_unitCharge_pos_iff hG hpre hx hxw,
      (sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw).1,
      (sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw).2.1,
      (sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw).2.2.1⟩

/-- **E-V-24(h)** (V.24(h), with V.D19). A persistent heavy derivation makes the
cost linear. Let a cyclic component be reachable from `s`. If for some `θ, ε > 0` every
attainable size has heavy mass `P^≥_n(θ) ≥ ε` and `δ < ε(e − 1)/(8e)`, every stage law at count
`N` has expected size at least `θ (1 − 1/e) N / 16`, at every repeat measure: a stage's own
repeats bound the mass it may put on derivations it draws often, and the heavy derivations of the
short lengths are such.

Reading: a productive grammar, base, repeat measure and sweep as in the section
conventions; the attainable sizes are those with `p_n > 0`, `p_n = strataSum P s n 1`
(`strataSum_one_eq`), and `P^≥_n(θ)` is `G.heavyMass P s n θ` (V.D19, in `[0, ∞]`); "every stage law
at count `N`" is read on the count at which the stage law is computed (V.D15): stage `j`'s law
`CappedRamp.stageLaws RatioCap.size … j`, computed at `N = N_{j+1}`, has expected size
(`lawMeanSize`) at least `θ (1 − 1/e) N_{j+1} / 16` (the factor `1 − 1/e` is the stage's share
`n_j / N_{j+1}` of a clock with slack; the law in force at every draw of the stage is then covered,
its index being at most `N_{j+1}`). `δ < 1` follows from `δ < ε(e − 1)/(8e)` and is not assumed; the
text after the colon is the route of the proof.

Widened: preconditioning and the bounds `θ ≤ 1`, `ε ≤ 1` are not assumed. -/
theorem ratioCap_stageLaws_heavy_size_floor {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → ENNReal.ofReal ε ≤ G.heavyMass P s n θ)
    (δ : ℝ) (hδ : 0 < δ) (hδε : δ < ε * (Real.exp 1 - 1) / (8 * Real.exp 1))
    (η : ℝ) (hη : 0 < η) (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ j : ℕ, ENNReal.ofReal (θ * (1 - Real.exp (-1)) * N (j + 1) / 16) ≤
      lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N j) := by
  exact Skeleton.ratioCap_stageLaws_heavy_size_floor hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hθ hε hheavy hδ hδε hη hN

/-- **E-V-24(h), every budget below the heavy mass** (V.24(h), with V.D19). Let a cyclic component
be reachable from `s`. If for some `θ, ε > 0` every attainable size has heavy mass `P^≥_n(θ) ≥ ε`,
then at every repeat measure and every budget `δ < ε` the law of draw `n` has expected size at
least `θ (ε − δ)² n/16` for all large `n`, the draws counted from `1`.

Reading: as `ratioCap_stageLaws_heavy_size_floor`; the draws are indexed from `0` in Lean, so the
draw of index `n` is the draw `n + 1` and the bound is read at `n + 1`; the threshold in `n` may
depend on the clock. The first statement of (h) holds at every stage, under a smaller budget.

Widened: preconditioning and the bounds `θ ≤ 1`, `ε ≤ 1` are not assumed. -/
theorem size_sweep_heavy_size_linear {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (θ ε : ℝ) (hθ : 0 < θ)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → ENNReal.ofReal ε ≤ G.heavyMass P s n θ)
    (δ : ℝ) (hδ : 0 < δ) (hδε : δ < ε)
    (η : ℝ) (hη : 0 < η) (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (θ * (ε - δ) ^ 2 / 16 * (n + 1)) ≤
      lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N (StageClock.stageOf N n)) := by
  exact Skeleton.ratioCap_stageLaws_heavy_size_linear hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hθ hheavy hδ hδε hη hN

/-- **E-V-24(h), at the collision measure every budget** (V.24(h), with V.D13(c), V.D19). Let a
cyclic component be reachable from `s`. If for some `θ > 0` every attainable size has a derivation
of within-size mass at least `θ`, then along the sweep at the collision measure, at every budget
`δ`, every stage law at count `N` has expected size at least `θ² N/(192 δ)`: the pairs of draws that
land on one heavy derivation are charged against the budget.

Reading: a productive grammar, base and sweep as in the section conventions; "every attainable size
has a derivation of within-size mass at least `θ`" is `0 < G.heavyMass P s n θ` wherever `p_n > 0`;
the collision measure is `Ramp.collisionMeasure` (V.D13(c)); "every stage law at count `N`" is read
as in `ratioCap_stageLaws_heavy_size_floor`. On V.22's grammar at the tie this is the last clause of
V.36′ (`witness_tiedBranchGrammar_tie_sweep_collision`).

Widened: every `δ > 0`, and `θ ≥ 0`. -/
theorem size_sweep_heavy_size_floor_collision {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → 0 < G.heavyMass P s n θ)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η) (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ j : ℕ, ENNReal.ofReal (1 / 192 * θ ^ 2 * N (j + 1) / δ) ≤
      lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount Ramp.collisionMeasure δ η N j) := by
  exact Skeleton.collisionMeasure_stageLaws_heavy_size_floor hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm hcyc hθ hheavy hδ hη hN

/-- **E-V-24(l)(i), the stage law's mass beyond the short derivations** (V.24(l)(i), with V.24(h),
V.D9, V.D15). Let a cyclic component be reachable from `s`. At every base,
every repeat measure, every `δ`, `ε_tr` and clock with slack, at every stage `j` (count
`N := N_{j+1}`), every size `L` and every real `c` with `D_{<L} ≤ cN`, the stage law
puts mass at least `1 − (δ + c)/(1 − 1/e)` on the sizes `≥ L`, and
`𝔼_{μ_j}|τ| ≥ (1 − (δ + c)/(1 − 1/e)) · 𝔼_{μ_j}[|τ| | |τ| ≥ L]`.

Reading: a productive grammar, base, repeat measure and sweep as in the section conventions; `μ_j`
is `CappedRamp.stageLaws RatioCap.size … j`, computed at the count `N (j + 1)`; `|τ|` is
`DerivationLaw.nodeCount`; `D_{<L}`, "the number of derivations of length below `L`", is
`Nat.card` of the subtype of `Der(s)` with `nodeCount τ < L` (a finite set: finitely many
derivations of each size, `Skeleton.finite_fiber_nodeCount`, so `Nat.card` reads no junk
`0`), compared with `c · N (j + 1)` in `ℝ`; `1/e` is `Real.exp (-1)`; the mass floor is in
`[0, ∞]` through `ENNReal.ofReal`; the conditional expectation `𝔼_{μ_j}[|τ| | |τ| ≥ L]` is
`lawMeanSize` of Mathlib's conditional measure `ProbabilityTheory.cond μ_j {L ≤ |τ|}` (the zero
measure when the event is null), and `𝔼_{μ_j}|τ|` is `lawMeanSize` of `μ_j`. Where
`δ + c ≥ 1 − 1/e` the floor is `0` and says nothing. The reason (the stage's
own draws find at least `n_j − δN` new derivations, at most `D_{<L}` of them short) is not stated.

Widened: preconditioning is not assumed, nor `c ≥ 0` (at a negative `c` the count hypothesis fails,
the count `N (j + 1)` being positive on a clock with slack). -/
theorem ratioCap_stageLaws_tail_mass_floor {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ (j L : ℕ) (c : ℝ),
      (Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < L} : ℝ) ≤
          c * N (j + 1) →
      ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) ≤
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
            {τ | L ≤ DerivationLaw.nodeCount τ} ∧
        ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
            lawMeanSize G s (ProbabilityTheory.cond
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
              {τ | L ≤ DerivationLaw.nodeCount τ}) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j) := by
  exact fun j L c hD => Skeleton.ratioCap_stageLaws_tail_mass_floor G s hG P hPp hPpos
    hPsub Pm hPm CappedRamp.RatioCap.size R hcyc δ hδ η hη N σ hN j L c hD

/-- **E-V-24(l)(ii), the base's expected size at or beyond `L`** (V.24(l)(ii)). `m_P(L) = (n̄_P −
𝔼_P[|τ|; |τ| < L]) / P(|τ| ≥ L)`, stated multiplied out: `m_P(L) · P(|τ| ≥ L) = n̄_P − 𝔼_P[|τ|; |τ|
< L]`.

Reading: `m_P(L) := 𝔼_P[|τ| | |τ| ≥ L]` is `lawMeanSize` of Mathlib's conditional measure
`ProbabilityTheory.cond Pm {L ≤ |τ|}`; `n̄_P` is `lawMeanSize G s Pm`; `𝔼_P[|τ|; |τ| < L]` is the
restricted lower integral of `nodeCount` over `{|τ| < L}`; all in `[0, ∞]`, the difference truncated
(the subtracted term is at most `L`, finite; both sides are `⊤` when `n̄_P` is). The value of `n̄_P`
at the flat base, the unit base's expected size `n̄_U` (I.30(b)), is not stated (see
`stageLaws_lawMeanSize_ge_of_monotone`).

Widened: stated for every probability measure `Pm` on `Der(s)`, not only a base's
law, with no finiteness of `n̄_P` and no cyclic reach (the identity is a split of an integral; the
division form needs `P(|τ| ≥ L) > 0`, which the multiplied-out form does not). -/
theorem lintegral_cond_mul_measure_eq_sub {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s)) (L : ℕ) :
    lawMeanSize G s (ProbabilityTheory.cond (Pm : Measure (G.Derivation s))
        {τ | L ≤ DerivationLaw.nodeCount τ}) *
        (Pm : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} =
      lawMeanSize G s Pm -
        ∫⁻ τ in {τ | DerivationLaw.nodeCount τ < L},
          (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s)) := by
  exact MeasureTheory.lintegral_cond_mul_measure_eq_sub (Pm : Measure (G.Derivation s))
    DerivationLaw.nodeCount L

/-- **E-V-24(l)(iii), the comparison at or beyond `L`** (V.24(l)(iii)). Whenever a law's length
factor against the base is nondecreasing on the sizes `≥ L`, its expected size at or beyond `L` is
at least the base's: `𝔼_μ[|τ| | |τ| ≥ L] ≥ m_P(L)` (two nondecreasing functions of the length are
positively correlated), stated multiplied out: `𝔼_μ[|τ|; |τ| ≥ L] · P(|τ| ≥ L) ≥ 𝔼_P[|τ|; |τ| ≥ L] ·
μ(|τ| ≥ L)`.

Reading: the factor hypothesis is the factor `μ{|τ| = n}/P{|τ| = n}` nondecreasing on
`L ≤ n ≤ n'`, multiplied out (`μ{|τ| = n} · P{|τ| = n'} ≤ μ{|τ| = n'} · P{|τ| = n}`);
`𝔼_μ[|τ|; |τ| ≥ L]` is the restricted lower integral of `nodeCount` over `{L ≤ |τ|}`; both
conditional expectations
(`𝔼_μ[|τ| | |τ| ≥ L]` and `m_P(L)`) are cleared by multiplying both sides by
`μ(|τ| ≥ L) · P(|τ| ≥ L)`, so the statement reads no division and holds when either event is null;
all in `[0, ∞]`.

Widened: stated for every pair of probability measures on `Der(s)` — a stage law `μ_j` of the sweep
against a base `P` is the instance used — since the comparison reads nothing of the sweep or of the
base but the hypothesis. -/
theorem setLIntegral_size_mul_measure_le {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm μ : ProbabilityMeasure (G.Derivation s)) (L : ℕ)
    (hmono : ∀ n n' : ℕ, L ≤ n → n ≤ n' →
      (μ : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n} *
          (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} ≤
        (μ : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} *
          (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n}) :
    (∫⁻ τ in {τ | L ≤ DerivationLaw.nodeCount τ},
        (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s))) *
        (μ : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} ≤
      (∫⁻ τ in {τ | L ≤ DerivationLaw.nodeCount τ},
        (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(μ : Measure (G.Derivation s))) *
        (Pm : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} := by
  exact CappedRamp.setLIntegral_size_mul_measure_le (Pm : Measure (G.Derivation s))
    (μ : Measure (G.Derivation s)) DerivationLaw.nodeCount L hmono

/-- **E-V-24(l), the floor beyond the short derivations under a rising factor** (V.24(l)(iii), with
V.D13(b), V.D15). Let a cyclic component be reachable from `s`. At every base, at every repeat
measure, at every `δ`, `ε_tr` and clock with slack, at every stage `j` (count `N := N_{j+1}`), every
size `L` and every real `c` with `D_{<L} ≤ cN` (at `δ + c ≥ 1 − 1/e` the floors are `0`): WHENEVER
the stage law's length factor `q_n/p_n` against the base is nondecreasing on the sizes `≥ L`,
`𝔼_{μ_j}|τ| ≥ (1 − (δ + c)/(1 − 1/e)) · m_P(L)`, and, by (ii), multiplied out,
`𝔼_{μ_j}|τ| · P(|τ| ≥ L) ≥ (1 − (δ + c)/(1 − 1/e)) · (n̄_P − 𝔼_P[|τ|; |τ| < L])`.

Reading: the base `P` (proper, strictly positive, subcritical) and its law `Pm`, the repeat measure
`R`, `D_{<L}`, `1/e`, `𝔼_{μ_j}|τ|` as in `ratioCap_stageLaws_tail_mass_floor`; `m_P(L)` (through
`ProbabilityTheory.cond`), `n̄_P` and `𝔼_P[|τ|; |τ| < L]` as in `lintegral_cond_mul_measure_eq_sub`;
the factor hypothesis is `setLIntegral_size_mul_measure_le`'s `hmono` at `μ = μ_j`
(`q_n · p_{n'} ≤ q_{n'} · p_n` for `L ≤ n ≤ n'`, multiplied out); the first conjunct is the floor,
the second its multiplied-out form, all in `[0, ∞]`. The value of `n̄_P` at the flat base
(V.24(l)(ii): the unit base's expected size `n̄_U`, I.30(b)) is not stated: `n̄_P`
is the base's own `lawMeanSize`. The floor is stated under the factor hypothesis, at every base and
repeat measure as in V.24(l), and unconditionally on the frontier range in
`ratioCap_stageLaws_frontier_floor` (V.24(l)(iv)). Whether the survival ratio
`μ_j(|τ| ≥ n)/P(|τ| ≥ n)` is nondecreasing at the flat base, with a cyclic component reachable as
here, which would give the floor there with no further hypothesis, is OPEN.

Widened: `c ≥ 0` is not assumed (at a negative `c` the count hypothesis fails); stated at every base
and repeat measure, not only the flat base at the exact and collision measures. -/
theorem stageLaws_lawMeanSize_ge_of_monotone {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ (j L : ℕ) (c : ℝ),
      (Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < L} : ℝ) ≤
          c * N (j + 1) →
      (∀ n n' : ℕ, L ≤ n → n ≤ n' →
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
            {τ | DerivationLaw.nodeCount τ = n} *
          (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} ≤
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
            {τ | DerivationLaw.nodeCount τ = n'} *
          (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n}) →
      ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
            lawMeanSize G s (ProbabilityTheory.cond (Pm : Measure (G.Derivation s))
              {τ | L ≤ DerivationLaw.nodeCount τ}) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j) ∧
        ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
            (lawMeanSize G s Pm -
              ∫⁻ τ in {τ | DerivationLaw.nodeCount τ < L},
                (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s))) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j) *
            (Pm : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} := by
  exact fun j L c hD hmono => CappedRamp.mul_lintegral_cond_le_of_monotone
    (Pm : Measure (G.Derivation s)) _ DerivationLaw.nodeCount L hmono
    (Skeleton.ratioCap_stageLaws_tail_mass_floor G s hG P hPp hPpos hPsub Pm hPm
      CappedRamp.RatioCap.size R hcyc δ hδ η hη N σ hN j L c hD).1

/-- **E-V-24(l)(iii), one stage** (V.24(l)(iii), with I.D18, V.D13(b), V.D15). Let a cyclic
component be reachable from `s`, and let the base give a longer derivation at most the mass of a
shorter one, as the flat law does. At a stage whose history is no staler at a longer derivation, the
stage law's length factor `q_n/p_n` is nondecreasing.

Reading: the base, the repeat measure and the sweep are as in
`stageLaws_lawMeanSize_ge_of_monotone`. At the flat law at `x < 1` a derivation of length `n` has
mass `x^n` over the partition function, so the hypothesis on the base holds, with equality within a
length. "The history is no staler at a longer derivation" is the gradient of the repeat measure
against the stages before `j`, at every candidate mass `q ∈ [0, 1]`, at most as large at a longer
derivation as at a shorter one. The conclusion is the hypothesis `hmono` of
`stageLaws_lawMeanSize_ge_of_monotone` at every `L`, multiplied out: `q_n · p_{n'} ≤ q_{n'} · p_n`
for `n ≤ n'`.

Widened: at every base whose masses do not grow with the length, not only the flat base. The
condition is on one stage: a history the sweep itself has made can be staler at a longer derivation,
and nothing is stated there. -/
theorem stageLaws_size_mul_le_of_grad_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hP : ∀ τ τ' : G.Derivation s, DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount τ' →
      τ'.prob P ≤ τ.prob P) (j : ℕ)
    (hgrad : ∀ τ τ' : G.Derivation s, DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount τ' →
      ∀ q, 0 ≤ q → q ≤ 1 →
      R.grad (StageClock.earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N) j)
          (StageClock.stageDrawCount N (N (j + 1)) j) τ' q ≤
        R.grad (StageClock.earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N) j)
          (StageClock.stageDrawCount N (N (j + 1)) j) τ q)
    (n n' : ℕ) (hn : n ≤ n') :
    (CappedRamp.stageLaws CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
          {τ | DerivationLaw.nodeCount τ = n} *
        (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} ≤
      (CappedRamp.stageLaws CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
          {τ | DerivationLaw.nodeCount τ = n'} *
        (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n} := by
  exact Skeleton.ratioCap_stageLaws_size_mul_le_of_grad_antitone G s hG P hPp hPpos hPsub Pm hPm
    CappedRamp.RatioCap.size R hcyc δ hδ η hη N σ hN hP j hgrad n n' hn

/-- **E-V-24(l)(iv), the floor on the frontier range** (V.24(l)(iv), with V.D13(b), V.D15, V.D16).
Let a cyclic component be reachable from `s`. At every base, every repeat measure, every `δ`, `ε_tr`
and clock with slack, at every stage `j` (count `N := N_{j+1}`), every length `L` at or beyond the
stage's frontier `𝒥_j` and every real `c` with `D_{<L} ≤ cN` (at `δ + c ≥ 1 − 1/e` the floors below
are `0`): the hypothesis of (iii) holds with equality on the sizes `≥ L` (at or beyond the frontier
the stage law is one lumped class carrying one factor), and `𝔼_{μ_j}|τ| ≥ (1 − (δ + c)/(1 − 1/e)) ·
m_P(L)`, and, by (ii), multiplied out, `𝔼_{μ_j}|τ| · P(|τ| ≥ L) ≥ (1 − (δ + c)/(1 − 1/e)) · (n̄_P −
𝔼_P[|τ|; |τ| < L])`.

Reading: a productive grammar, base, repeat measure and sweep as in
`ratioCap_stageLaws_tail_mass_floor` (every base, every repeat measure, no flat-base or measure
hypothesis); `D_{<L}`, `1/e`, `𝔼_{μ_j}|τ|` as in `ratioCap_stageLaws_tail_mass_floor`; `m_P(L)`
(through `ProbabilityTheory.cond`), `n̄_P` and `𝔼_P[|τ|; |τ| < L]` as in
`lintegral_cond_mul_measure_eq_sub`; the frontier `𝒥_j` is the local `sweepFrontier G s Pm R δ η N
j` (`CappedRamp.truncationLevel RatioCap.size` of stage `j` against its history and with its own
draw count — the `J` that `CappedRamp.exists_factorLaw_stageLaws` names), and "at or beyond the
frontier" is `sweepFrontier … j ≤ L`; "the hypothesis of (iii) holds with equality" is the first
conjunct, `setLIntegral_size_mul_measure_le`'s factor hypothesis at `μ = μ_j` with `=` for `≤` (`q_n
· p_{n'} = q_{n'} · p_n` for `L ≤ n ≤ n'`, in `[0, ∞]`); the second and third conjuncts are
`stageLaws_lawMeanSize_ge_of_monotone`'s two conjuncts at the base `P`, all in `[0, ∞]`. That the
stage law's size law at or beyond `L` is the base's conditioned on `|τ| ≥ L` is carried by the first
conjunct, not stated separately.

Widened: preconditioning is not read, nor `c ≥ 0` (at a
negative `c` the count hypothesis fails, the count `N (j + 1)` being positive on a clock with
slack). -/
theorem ratioCap_stageLaws_frontier_floor {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ (j L : ℕ) (c : ℝ),
      (Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < L} : ℝ) ≤
          c * N (j + 1) →
      sweepFrontier G s Pm R δ η N j ≤ L →
      (∀ n n' : ℕ, L ≤ n → n ≤ n' →
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
            {τ | DerivationLaw.nodeCount τ = n} *
          (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} =
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
            {τ | DerivationLaw.nodeCount τ = n'} *
          (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n}) ∧
      ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
            lawMeanSize G s (ProbabilityTheory.cond (Pm : Measure (G.Derivation s))
              {τ | L ≤ DerivationLaw.nodeCount τ}) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j) ∧
        ENNReal.ofReal (1 - (δ + c) / (1 - Real.exp (-1))) *
            (lawMeanSize G s Pm -
              ∫⁻ τ in {τ | DerivationLaw.nodeCount τ < L},
                (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s))) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount R δ η N j) *
            (Pm : Measure (G.Derivation s)) {τ | L ≤ DerivationLaw.nodeCount τ} := by
  exact fun j L c hD hL => Skeleton.ratioCap_stageLaws_frontier_floor G s hG P hPp hPpos
    hPsub Pm hPm CappedRamp.RatioCap.size R hcyc δ hδ η hη N σ hN j L c hD hL

/-- **E-V-24(i), witness: the gap on V.22's grammar** (V.24(i), with V.22, V.D19). On V.22's
grammar the order-one gap is `ln b − max(ln a, ln(b/2))` when `a < b` (positive:
(e) applies) and `0` when `a ≥ b`.

Reading: the skeleton is `tiedBranchGrammar`; a base whose rows have V.22's form is as in
`witness_tiedBranchGrammar_lawMeanSize_linear` (proper, strictly positive, subcritical rows `P`,
`(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, the start row free); the gap is
`orderOneGap P 0`; "(e) applies" is the positivity of the gap; the cyclic reach is
`witness_tiedBranchGrammar_discoveryExponent_eq`'s, not restated. -/
theorem witness_tiedBranchGrammar_orderOneGap :
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      ∀ P : tiedBranchGrammar.ProdFun, tiedBranchGrammar.IsProperLaw P
          → tiedBranchGrammar.IsPositiveLaw P →
        tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
        (a < b → tiedBranchGrammar.orderOneGap P 0 =
            Real.log b - max (Real.log a) (Real.log (b / 2)) ∧
          0 < tiedBranchGrammar.orderOneGap P 0) ∧
        (b ≤ a → tiedBranchGrammar.orderOneGap P 0 = 0) := by
  exact PricedGrammars.TiedBranchGap.orderOneGap_witness

/-- **E-V-24(i), witness: the Diversity base** (V.24(i), with V.24(c), IV.D5).
On V.22's grammar the Diversity base is among the bases of (c) (`a > b`): its rows at `A` and `B`
are the unit base's, those rules referencing nothing outside their components.

Reading: the skeleton is `tiedBranchGrammar`; the Diversity base's rows are `diversityBase.rows`
(IV.D5), the unit base's `chart unitCharge equalShares` (I.D18); "among the bases of (c)" is: the
rows are proper, strictly positive and subcritical and have V.22's form `(a, 1 − a)` at `A`,
`(b/2, b/2, (1 − b)/3 ×3)` at `B` with `0 < b < a < 1`; "its rows at `A` and `B` are the unit
base's" is stated as the equality of the rows there; the closing words, on what those rules
reference, are the reason and are not stated separately. -/
theorem witness_tiedBranchGrammar_diversityBase_rows :
    tiedBranchGrammar.IsProperLaw tiedBranchGrammar.diversityBase.rows ∧
      tiedBranchGrammar.IsPositiveLaw tiedBranchGrammar.diversityBase.rows ∧
      tiedBranchGrammar.IsSubcriticalLaw tiedBranchGrammar.diversityBase.rows ∧
      (∀ e : tiedBranchGrammar.Production 1, tiedBranchGrammar.diversityBase.rows 1 e =
        tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares 1 e) ∧
      (∀ e : tiedBranchGrammar.Production 2, tiedBranchGrammar.diversityBase.rows 2 e =
        tiedBranchGrammar.chart tiedBranchGrammar.unitCharge tiedBranchGrammar.equalShares 2 e) ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧ a < 1 ∧
        (∀ e : tiedBranchGrammar.Production 1,
          tiedBranchGrammar.diversityBase.rows 1 e = if e.val = 0 then a else 1 - a) ∧
        ∀ e : tiedBranchGrammar.Production 2,
          tiedBranchGrammar.diversityBase.rows 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3 := by
  exact PricedGrammars.TiedBranchGap.diversity_witness

/-- **E-V-24(i), witness: one exit at `B`** (V.24(i), with V.24(e)). With `B`'s
exits reduced to one (`B → b₁⟨B⟩ | b₂⟨B⟩ | e`) the unit base has `b > a` and (e) applies.

Reading: the skeleton is `oneExitGrammar`; the unit base is `chart unitCharge equalShares` (I.D18);
"`b > a`" is: its rows are proper, strictly positive and subcritical, of the form `(a, 1 − a)` at
`A` and `(b/2, b/2, 1 − b)` at `B` with `0 < a < b < 1`; "(e) applies" is (e)'s two hypotheses: a
cyclic component is reachable from `S` and the order-one gap of the unit base is positive, on an
admissible skeleton (productive, preconditioned at the start `0`). -/
theorem witness_oneExitGrammar_orderOneGap_pos :
    oneExitGrammar.Productive ∧ oneExitGrammar.IsPreconditioned 0 ∧
    ¬ Condensation.IsAcyclicBelow oneExitGrammar 0 ∧
      oneExitGrammar.IsProperLaw
        (oneExitGrammar.chart oneExitGrammar.unitCharge oneExitGrammar.equalShares) ∧
      oneExitGrammar.IsPositiveLaw
        (oneExitGrammar.chart oneExitGrammar.unitCharge oneExitGrammar.equalShares) ∧
      oneExitGrammar.IsSubcriticalLaw
        (oneExitGrammar.chart oneExitGrammar.unitCharge oneExitGrammar.equalShares) ∧
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
        (∀ e : oneExitGrammar.Production 1,
          oneExitGrammar.chart oneExitGrammar.unitCharge oneExitGrammar.equalShares 1 e =
            if e.val = 0 then a else 1 - a) ∧
        ∀ e : oneExitGrammar.Production 2,
          oneExitGrammar.chart oneExitGrammar.unitCharge oneExitGrammar.equalShares 2 e =
            if e.val ≤ 1 then b / 2 else 1 - b) ∧
      0 < oneExitGrammar.orderOneGap
        (oneExitGrammar.chart oneExitGrammar.unitCharge oneExitGrammar.equalShares) 0 := by
  exact PricedGrammars.OneExitWitness.one_exit_witness

/-- **E-V-24(m)(i), a spread base costs the logarithm** (V.24(m)(i), with V.24(e), V.17(b), V.D15,
V.D16). Let the base be spread: for every `X ≥ 1` some length `n ≤ a ln X + b` of positive base mass
has every derivation at mass at most `p_n/X`. Then along the sweep, at every repeat measure and
every budget, every stage law used up to `N` has strength, relative entropy from the base, frontier
and expected length `O(ln N)`, and the expected number of nodes generated through `N` is `Θ(N ln N)`
while `𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`. Nothing is asked of the order-one gap.

Reading: a productive grammar, base, repeat measure and sweep as in the section conventions; the two
bounds are read as in `size_orderOneGap_sweep_log_upper` and `ratioCap_orderOneGap_sweep_nodes`, the
constants depending on the base, the repeat measure, `δ` and `ε_tr` only. By
`exists_spread_of_orderOneGap_pos` a base with a positive order-one gap is spread, so (e) is a case
of this statement; `witness_evenSizeTieGrammar_sweep_cost` is a spread base with a zero gap.

Widened: a cyclic component reachable from `s` is not assumed (the spread gives it: finitely many
derivations have a least mass), and `a`, `b` are any reals. -/
theorem size_sweep_cost_of_spread {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hsp : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        sweepStrength G s Pm R δ η N (StageClock.stageOf N i) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        (sweepFrontier G s Pm R δ η N (StageClock.stageOf N i) : ℝ) ≤ C * Real.log n ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i)) ≤
          ENNReal.ofReal (C * Real.log n)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) := by
  exact Skeleton.ratioCap_sweep_cost_of_spread hG hPp hPpos hPsub Pm hPm
    CappedRamp.RatioCap.size R (fun F m lam J =>
      CappedRamp.RatioCap.size_cap_le_sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    hsp hδ hδ1 hη

/-- **E-V-24(m)(ii), a base spread outside a heavy set** (V.24(m)(ii), with V.D13(b), V.D15). Let a
set `H` of derivations and a share `h` be such that for every `X ≥ 1` some length `n ≤ a ln X + b`
of positive base mass has its derivations in `H` carrying at most the share `h` of `p_n` and each
other derivation at most `p_n/X`. At a repeat measure whose gradient is bounded by `Λ`, at every
budget `δ` with `h·Λ < δ < 1`, the strength, the relative entropy from the base and the expected
length of every stage law used up to `N` are `O(ln N)`, and the expected number of nodes generated
through `N` is `Θ(N ln N)` while `𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`. At the exact measure `Λ = 1`: a budget
above the heavy share is enough.

Reading: as `size_sweep_cost_of_spread`; "the gradient is bounded by `Λ`" is `R.bound F m ≤ Λ` at
every history `F` and every number `m` of draws of a stage (V.D13(b)); the collision measure has no
such bound, its gradient growing with the count, and the statement does not reach it. On V.22's
grammar at the tie, with `H` the derivations through the rigid component and `h = π_A`, this is the
upper half of V.36′ (`witness_tiedBranchGrammar_tie_sweep_log`). The frontier is not bounded here.

Widened: a cyclic component reachable from `s` is not assumed, nor `h ≥ 0`; the bound holds at every
ratio cap (`Skeleton.ratioCap_sweep_cost_of_heavySpread`), and is stated at the sweep's. -/
theorem size_sweep_cost_of_heavySpread {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (Λ : ℝ)
    (hΛ : ∀ {ι : Type} (F : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    (H : Set (G.Derivation s)) (h : ℝ)
    (hsp : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n} ∩ H) ≤
        ENNReal.ofReal h *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → τ ∉ H → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hhΛ : h * Λ < δ) (η : ℝ) (hη : 0 < η) :
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        sweepStrength G s Pm R δ η N (StageClock.stageOf N i) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i)) ≤
          ENNReal.ofReal (C * Real.log n)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) := by
  exact Skeleton.ratioCap_sweep_cost_of_heavySpread hG hPp hPpos hPsub Pm hPm
    CappedRamp.RatioCap.size R hΛ hsp hδ hδ1 hhΛ hη

/-- **E-V-24(m)(iii), few derivations cost a power of the count** (V.24(m)(iii), with V.D15). Let a
cyclic component be reachable from `s`, and let at most `D K^q` derivations from `s` have length
below `K`, for every `K` (`D > 0`, `q ≥ 1`). Then at every repeat measure and every budget the law
of draw `n`, the draws counted from `1`, has expected length at least
`((1 − δ)/4)·((1 − δ) n/(4D))^{1/q}` for all large `n`: once the budget is spent, a stage of `m`
draws finds `(1 − δ)m` derivations new to it, and there are too few short ones.

Reading: a productive grammar, base, repeat measure and sweep as in the section conventions; the
number of derivations of length below `K` is `Nat.card` of the subtype (a finite set); the draws are
indexed from `0` in Lean, so the draw of index `n` is the draw `n + 1` and the bound is read at
`n + 1`. -/
theorem size_sweep_size_floor_of_card_le {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (D : ℝ) (hD : 0 < D) (q : ℕ) (hq : q ≠ 0)
    (hfew : ∀ K : ℕ, ((Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < K} : ℕ) : ℝ) ≤
      D * (K : ℝ) ^ q)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 - δ) / 4 * ((1 - δ) * (n + 1) / (4 * D)) ^ (1 / (q : ℝ))) ≤
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N (StageClock.stageOf N n)) := by
  exact Skeleton.ratioCap_stageLaws_size_floor_of_card_le hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hD hq hfew hδ hδ1 hη hN

/-- **E-V-24(m)(iii), boundedly many derivations of each length** (V.24(m)(iii), with V.24(d),
V.D15). Let a cyclic component be reachable from `s`, and let at most `D` derivations from `s` have
length `n`, for every `n`. Then at every repeat measure and every budget the law of draw `n`, the
draws counted from `1`, has expected length at least `(1 − δ)² n/(16 D)` for all large `n`.

Reading: as `size_sweep_size_floor_of_card_le`; the number of derivations of length `n` is
`DerivationSizeCount.exactCount G s n`. A rigid reach alone is not enough: see
`witness_rigidSeriesGrammar_size_upper_tie`. -/
theorem size_sweep_size_linear_of_exactCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (D : ℕ) (hD : ∀ n : ℕ, DerivationSizeCount.exactCount G s n ≤ D)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((1 - δ) ^ 2 / (16 * D) * (n + 1)) ≤
      lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R δ η N (StageClock.stageOf N n)) := by
  exact Skeleton.ratioCap_stageLaws_size_linear_of_exactCount_le hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm R hcyc hD hδ hδ1 hη hN

/-- **E-V-24(m)(iv), a base spread over a window of lengths** (V.24(m)(iv), with V.D15, V.D16). Let
`g` be such that for every `X ≥ 1` some finite nonempty set `S` of lengths of positive base mass,
each at most `g(X)`, has each of its derivations at mass at most `|S| p_n/X`, `n` its length. Then,
the truncation tolerance fixed, there is one constant `C` such that at every repeat measure, every
budget and on every clock the stage law `μ_j` has relative entropy from the base and expected length
at most `C (1 + g(N_{j+1}/δ))`.

Reading: a productive grammar, base and sweep as in the section conventions; `p_n` is the mass of
the preimage of `{n}` under `nodeCount`; the bound is read at the checkpoint `N_{j+1}`, the count at
the end of stage `j`. With one length in `S` and `g` logarithmic the hypothesis is that of
`size_sweep_cost_of_spread`. Neither the strength nor the frontier is bounded here.

Widened: a cyclic component reachable from `s` is not assumed, the windows give it; the constant
serves every ratio cap (`Skeleton.ratioCap_stageLaws_size_le_of_window`), and is stated at the
sweep's. -/
theorem size_sweep_size_upper_of_window {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (g : ℝ → ℝ)
    (hwin : ∀ X : ℝ, 1 ≤ X → ∃ S : Finset ℕ, S.Nonempty ∧
      (∀ n ∈ S, (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
        (n : ℝ) ≤ g X) ∧
      ∀ τ, DerivationLaw.nodeCount τ ∈ S → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤ S.card *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹'
            {DerivationLaw.nodeCount τ}))
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : RepeatMeasure (G.Derivation s)) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C * (1 + g (N (j + 1) / δ))) ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N j) ≤
          ENNReal.ofReal (C * (1 + g (N (j + 1) / δ))) := by
  obtain ⟨C, hC, h⟩ :=
    Skeleton.ratioCap_stageLaws_size_le_of_window hG hPp hPpos hPsub Pm hPm hwin hη
  exact ⟨C, hC, h CappedRamp.RatioCap.size⟩

end CostEveryBase

section FlatBaseVariational

open scoped NNReal

/-- **E-V-35(a), the flat-base identity** (V.35, with I.D18, V.D14). Let the
base be the flat law `ℙ_x` at a parameter `x` below the singular point. For every law `Q` on
`Der(s)`, `KL(Q ‖ ℙ_x) = −H(Q) + ln(1/x) 𝔼_Q|τ| + ln 𝒞_s(x)`, so the Lagrangian of
V.D14 reads `ℒ_λ(Q) = −H(Q) + ln(1/x) 𝔼_Q|τ| + λ ℛ_d(N; Q) + ln 𝒞_s(x)`, at every repeat measure.

Reading: admissible grammar as in the section conventions; the history `hist` of `j` draws and the
stage draw count `nj` are arbitrary (any history laws, no clock read); the repeat measure is any
`R : RepeatMeasure` on `Der(s)`; the flat law at `x ∈ (0, x_G)` is named by its rows
`G.sizeTiltRows G.unitCharge x` (`x_G = G.sizeWall G.unitCharge s`), its law `Pm` the derivation
measure of these rows (`∃ hPp`, as in `size_flatBase_sweep_log_upper`); a law on `Der(s)` is a
probability measure `Q`; `H(Q)` is the library entropy of a countable derivation law
`CountableResidual.treeEntropy` of `Q`'s point masses, read through `toReal`; `𝔼_Q|τ|` is
`lawMeanSize` (in `[0, ∞]`); `𝒞_s(x)` is `BranchingGap.sizeTransform G G.unitCharge x s` (finite
below `x_G`); `ℛ_d(N; Q)` is the per-draw reading `R.perDraw hist Q nj` and `ℒ_λ` the library
`Ramp.lagrangian` (`KL + λ·ℛ_d`, in `[0, ∞]`), at every `λ ≥ 0`. Both identities are stated in
`EReal`, so an infinite expected size is carried (`KL = ⊤` then, `x < 1` on an infinite `Der(s)`; at
`x ≥ 1` `Der(s)` is finite). At a law of infinite entropy the entropy term reads `0` (`toReal`).

Widened: the history and the stage draw count need not come from a clock, and `Q` need not have
finite entropy. -/
theorem rampFlatBase_objective_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (x : ℝ) (hx : 0 < x) (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      (Pm : Measure (G.Derivation s)) =
        G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (nj : ℕ) :
    ∀ Q : ProbabilityMeasure (G.Derivation s),
      ((InformationTheory.discreteRelEntropy (Q : Measure (G.Derivation s))
          (Pm : Measure (G.Derivation s)) : ℝ≥0∞) : EReal) =
        -(((CountableResidual.treeEntropy G
              (fun τ => (Q : Measure (G.Derivation s)) {τ})).toReal : ℝ) : EReal) +
          ((Real.log (1 / x) : ℝ) : EReal) * ((lawMeanSize G s Q : ℝ≥0∞) : EReal) +
          ((Real.log (BranchingGap.sizeTransform G G.unitCharge x s).toReal : ℝ) : EReal) ∧
      ∀ lam : ℝ≥0,
        ((Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
            (Q : Measure (G.Derivation s)) : ℝ≥0∞) : EReal) =
          -(((CountableResidual.treeEntropy G
                (fun τ => (Q : Measure (G.Derivation s)) {τ})).toReal : ℝ) : EReal) +
            ((Real.log (1 / x) : ℝ) : EReal) * ((lawMeanSize G s Q : ℝ≥0∞) : EReal) +
            (((lam : ℝ≥0∞) * R.perDraw hist (Q : Measure (G.Derivation s)) nj : ℝ≥0∞) :
              EReal) +
            ((Real.log (BranchingGap.sizeTransform G G.unitCharge x s).toReal : ℝ) : EReal) := by
  exact Skeleton.rampFlatBase_objective_eq G s hG hpre x hx hxw Pm hPm R hist nj

/-- **E-V-35(b), uniformising within the sizes** (V.35). At the flat base,
replacing `Q` within every size by the uniform law — the member of `F(ℙ_x)` with `Q`'s length
law — does not raise the divergence and, when the history is uniform within every size (as along
the sweep at the flat base), does not raise `ℛ_d(N; Q)`, at every repeat measure (each `ℛ_τ` is
convex and reads `τ` only through the history's masses on it, V.D13(b)).

Reading: as `rampFlatBase_objective_eq`, with the history the earlier stages of laws `law` on any
checkpoint sequence `N` (`hhist`); "the history is uniform within every size" is a hypothesis of the
second clause only, on the history laws (every earlier stage's law gives equal mass to any two
derivations of one length); "the uniform law with `Q`'s size law" is any probability law `Q'` on
`Der(s)`, uniform within every size, with `Q'(|τ| = n) = Q(|τ| = n)` for every `n` (it exists and is
unique; it is the member of `F(ℙ_x)`, or of its closure when `Q` misses a length, with that length
law — `ℙ_x` being uniform within every size, E-I-29(c)); "does not raise the divergence" is
`KL(Q' ‖ ℙ_x) ≤ KL(Q ‖ ℙ_x)`; `ℛ_d` is as in `rampFlatBase_objective_eq`. The parenthetical is the
route of the proof.

Widened: the checkpoints `N` need not have slack, and the stage draw count need not be read off
them. -/
theorem rampFlatBase_sizeUniform_le {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (x : ℝ) (hx : 0 < x) (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      (Pm : Measure (G.Derivation s)) =
        G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) :
    ∀ Q : ProbabilityMeasure (G.Derivation s),
      (∃ Q' : ProbabilityMeasure (G.Derivation s),
        (∀ τ τ' : G.Derivation s,
          DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
            (Q' : Measure (G.Derivation s)) {τ} = (Q' : Measure (G.Derivation s)) {τ'}) ∧
        ∀ n : ℕ, (Q' : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n} =
          (Q : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n}) ∧
      ∀ Q' : ProbabilityMeasure (G.Derivation s),
        (∀ τ τ' : G.Derivation s,
          DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
            (Q' : Measure (G.Derivation s)) {τ} = (Q' : Measure (G.Derivation s)) {τ'}) →
        (∀ n : ℕ, (Q' : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n} =
          (Q : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n}) →
        InformationTheory.discreteRelEntropy (Q' : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          InformationTheory.discreteRelEntropy (Q : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ∧
        ((∀ i < j, ∀ τ τ' : G.Derivation s,
            DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
              (law i : Measure (G.Derivation s)) {τ} =
                (law i : Measure (G.Derivation s)) {τ'}) →
          R.perDraw hist (Q' : Measure (G.Derivation s)) nj ≤
            R.perDraw hist (Q : Measure (G.Derivation s)) nj) := by
  exact Skeleton.rampFlatBase_sizeUniform_le G s hG hpre x hx hxw Pm hPm
    R N law j hist hhist nj

/-- **E-V-35(c), the ramp minimises over all laws** (V.35). At the flat base,
under a history uniform within every size, the ramp at every strength minimises `ℒ_λ` over all
laws on `Der(s)`, not only over the family, at every repeat measure: it is the law of greatest
entropy under a multiplier `ln(1/x)` per node and `λ` per expected repeat.

The phrase "the law of greatest entropy under a multiplier …" is this minimisation read through the
identity of `rampFlatBase_objective_eq` and is not a separate proposition. At a base not uniform
within some size the ramp has no such reading: `exists_lagrangian_lt_truncatedProjection`.
Reading: as `rampFlatBase_sizeUniform_le`, with the history uniform within every size
(`huni`); the ramp at `λ ≥ 0` is the untruncated `Ramp.truncatedProjection Pm nodeCount ⊤ R hist nj
λ` (`Q_λ`, the minimiser over `F(ℙ_x)`, E-V-27(a)); "all laws on `Der(s)`" is every probability
measure on `G.Derivation s`; `ℒ_λ` is `Ramp.lagrangian` in `[0, ∞]`. -/
theorem rampFlatBase_untruncatedProjection_lagrangian_le {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (x : ℝ) (hx : 0 < x) (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
      (Pm : Measure (G.Derivation s)) =
        G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j)
    (huni : ∀ i < j, ∀ τ τ' : G.Derivation s,
      DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' →
        (law i : Measure (G.Derivation s)) {τ} = (law i : Measure (G.Derivation s)) {τ'}) :
    ∀ (lam : ℝ≥0) (Q : ProbabilityMeasure (G.Derivation s)),
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam :
            Measure (G.Derivation s)) ≤
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Q : Measure (G.Derivation s)) := by
  exact Skeleton.rampFlatBase_untruncatedProjection_lagrangian_le G s hG hpre x hx
    hxw Pm hPm R N σ hN law j hist hhist nj hnj huni

open Ramp DerivationLaw in
/-- **E-V-35(c), at a base not uniform within a size** (V.35). Let the base, any probability law on
the derivations from `s`, give different masses to two derivations of one size. Let the reference
law `P₀` charge every derivation and be uniform within every size, let the checkpoints have slack
and let the laws of the earlier stages be uniform within every size. Then at every strength `λ ≥ 0`
and every repeat measure some law on the derivations has a smaller penalised objective against `P₀`
than the ramp of the base. So the ramp of such a base is not the law of greatest entropy under
prices on the size and on the expected repeats.

Reading: the ramp is the untruncated `Ramp.truncatedProjection` of the base; the objective is
`Ramp.lagrangian` against `P₀`, in `[0, ∞]`. The skeleton is finite; productivity is not used. -/
theorem exists_lagrangian_lt_truncatedProjection {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (P P₀ : ProbabilityMeasure (G.Derivation s))
    {τ₁ τ₂ : G.Derivation s} (hsize : nodeCount τ₁ = nodeCount τ₂)
    (hne : (P : Measure (G.Derivation s)) {τ₁} ≠ (P : Measure (G.Derivation s)) {τ₂})
    (hP0 : ∀ τ, (P₀ : Measure (G.Derivation s)) {τ} ≠ 0)
    (hPu : ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (P₀ : Measure (G.Derivation s)) {τ} = (P₀ : Measure (G.Derivation s)) {τ'})
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (j : ℕ) (huni : ∀ i < j, ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (law i : Measure (G.Derivation s)) {τ} = (law i : Measure (G.Derivation s)) {τ'})
    (lam : ℝ≥0) :
    ∃ Q : ProbabilityMeasure (G.Derivation s),
      lagrangian (P₀ : Measure (G.Derivation s)) R (StageClock.earlierStages N law j)
          (StageClock.stageDrawCount N (N (j + 1)) j) lam (Q : Measure (G.Derivation s)) <
        lagrangian (P₀ : Measure (G.Derivation s)) R (StageClock.earlierStages N law j)
          (StageClock.stageDrawCount N (N (j + 1)) j) lam
          (truncatedProjection P nodeCount ⊤ R (StageClock.earlierStages N law j)
            (StageClock.stageDrawCount N (N (j + 1)) j) lam : Measure (G.Derivation s)) := by
  exact Skeleton.exists_lagrangian_lt_truncatedProjection G s P P₀ hsize hne hP0 hPu R hN law j huni
    lam

open Ramp DerivationLaw RampBaseUniformWitness in
/-- **E-V-35(c), witness** (V.35; a witness grammar). On `S → a | b` with the base law
`(9/10, 1/10)`, at the first stage of any checkpoints with slack, for every repeat measure, every
strength and every reference law that charges both derivations and gives them equal mass, some law
has a smaller penalised objective than the ramp.

Reading: `RampBaseUniformWitness.twoWordSkeleton`; both derivations have one node. -/
theorem witness_rampBaseUniform_exists_lagrangian_lt
    (P₀ : ProbabilityMeasure (twoWordSkeleton.Derivation ()))
    (hP0 : ∀ τ, (P₀ : Measure (twoWordSkeleton.Derivation ())) {τ} ≠ 0)
    (hPu : ∀ τ τ' : twoWordSkeleton.Derivation (), nodeCount τ = nodeCount τ' →
      (P₀ : Measure (twoWordSkeleton.Derivation ())) {τ} =
        (P₀ : Measure (twoWordSkeleton.Derivation ())) {τ'})
    (R : RepeatMeasure (twoWordSkeleton.Derivation ())) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (twoWordSkeleton.Derivation ())) (lam : ℝ≥0) :
    ∃ Q : ProbabilityMeasure (twoWordSkeleton.Derivation ()),
      lagrangian (P₀ : Measure (twoWordSkeleton.Derivation ())) R
          (StageClock.earlierStages N law 0) (StageClock.stageDrawCount N (N 1) 0) lam
          (Q : Measure (twoWordSkeleton.Derivation ())) <
        lagrangian (P₀ : Measure (twoWordSkeleton.Derivation ())) R
          (StageClock.earlierStages N law 0) (StageClock.stageDrawCount N (N 1) 0) lam
          (truncatedProjection skewBase nodeCount ⊤ R (StageClock.earlierStages N law 0)
            (StageClock.stageDrawCount N (N 1) 0) lam :
              Measure (twoWordSkeleton.Derivation ())) := by
  exact RampBaseUniformWitness.exists_lagrangian_lt P₀ hP0 hPu R hN law lam

open Ramp DerivationLaw RampBaseUniformWitness OneRuleTwoTerminalsWitness OneSizeStageWitness in
/-- **E-V-35(c), witness: the hypothesis on the history is needed** (V.35; a witness grammar). On
`S → a | b`, admissible at every positive charge, the law `(1/2, 1/2)` is proper, strictly positive
and subcritical and is the flat law at every parameter `x > 0`. At that base, with checkpoints with
slack and a first stage whose draws all fall on `a`, the ramp of the second stage is the base at
every strength, and from some strength on another law has a smaller penalised objective.

Reading: `twoWordSkeleton`; the base is `evenBase`, the derivation law of `evenLaw`; the first
stage is `law 0`, the point mass at `a`; the ramp is the untruncated `Ramp.truncatedProjection`;
the objective is `Ramp.lagrangian` against the base. -/
theorem witness_evenBase_exists_lagrangian_lt_of_history :
    (∀ γ : twoWordSkeleton.ProdFun, twoWordSkeleton.IsPositiveCharge γ →
      twoWordSkeleton.IsAdmissibleGrammar () γ) ∧
    twoWordSkeleton.IsProperLaw evenLaw ∧ twoWordSkeleton.IsPositiveLaw evenLaw ∧
    twoWordSkeleton.IsSubcriticalLaw evenLaw ∧
    (∀ x : ℝ, 0 < x →
      ENNReal.ofReal x < twoWordSkeleton.sizeWall twoWordSkeleton.unitCharge () ∧
      twoWordSkeleton.sizeTiltRows twoWordSkeleton.unitCharge x = evenLaw) ∧
    ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ law : ℕ → ProbabilityMeasure (twoWordSkeleton.Derivation ()),
        (law 0 : Measure (twoWordSkeleton.Derivation ())) = Measure.dirac (word true) →
          (∀ lam : ℝ≥0, truncatedProjection evenBase nodeCount ⊤ exactMeasure
              (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam =
                evenBase) ∧
          ∃ lam₀ : ℝ≥0, ∀ lam, lam₀ ≤ lam →
            ∃ Q : ProbabilityMeasure (twoWordSkeleton.Derivation ()),
              lagrangian (evenBase : Measure (twoWordSkeleton.Derivation ())) exactMeasure
                  (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam
                  (Q : Measure (twoWordSkeleton.Derivation ())) <
                lagrangian (evenBase : Measure (twoWordSkeleton.Derivation ())) exactMeasure
                  (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam
                  (truncatedProjection evenBase nodeCount ⊤ exactMeasure
                    (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam :
                      Measure (twoWordSkeleton.Derivation ())) := by
  exact ⟨fun _ hγ =>
      ⟨fun _ => CountFlow.UsedReaches.refl, twoWordSkeleton_productive, hγ.isActiveCharge ()⟩,
    evenLaw_isProperLaw, fun _ _ => one_half_pos,
    OneRuleTwoTerminalsWitness.isSubcriticalLaw_of_nonneg evenLaw_isProperLaw.1,
    fun _ hx =>
      ⟨(Skeleton.sizeWall_eq_top_of_finite (OneSizeStageWitness.finite_derivation)).symm ▸
        ENNReal.ofReal_lt_top, sizeTiltRows_unitCharge_eq_evenLaw hx⟩,
    fun _ _ hN law hlaw => OneSizeStageWitness.exists_lagrangian_lt_of_history hN law hlaw⟩

end FlatBaseVariational

/-! ### V.36 — the exact tie: linear cost for small budgets (witness) -/

/-- **E-V-36, witness: the heavy mass at the tie** (V.36, with V.22, V.24(h), V.D19). On V.22's
grammar at `a = b`, with start row `(π_A, π_B)`, `π_A ∈ (0, 1)`: at every attainable size `n`, `A`'s
one derivation of size `n` carries the share `π_A` of the length's mass (the `B`-derivations of size
`n` carry `π_B b^{n−2}(1 − b)` in all, `A`'s carries `π_A a^{n−2}(1 − a)` — the start node counts in
`|τ|` — and `a = b`), so the heavy mass of V.24(h) satisfies `P^≥_n(θ) ≥ π_A` at `θ = π_A` for every
attainable `n`.

Reading: the skeleton is `tiedBranchGrammar` (`S = 0`, `A = 1`, `B = 2`; production `0` of `S` is
`⟨A⟩`, production `0` of `A` is `⟨A⟩`, productions `0`, `1` of `B` are `b₁⟨B⟩`, `b₂⟨B⟩`); "at
`a = b`, with start row `(π_A, π_B)`" is a base (proper, strictly positive, subcritical rows `P`,
as in `witness_tiedBranchGrammar_lawMeanSize_linear`) whose rows are `(π_A, 1 − π_A)` at `S`, `(a, 1
− a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B` (V.22's form with `b = a`), every `π_A, a ∈ (0,
1)`; `|τ|` is `nodeCount` (the expanding nodes, the start node among them: the attainable sizes are
`n ≥ 2`, the exponent `n − 2` is the number of stays); "`A`'s one derivation" is the derivations
never visiting `B` (`visitCount 2 = 0`; at most one per size,
`witness_tiedBranchGrammar_lawMeanSize_linear`), the `B`-derivations those visiting it; the two
strata are stated at `n ≥ 2`, the share identity at every `n` (both sides vanish below `2`),
multiplied out; the heavy-mass clause is in E-V-24(h)'s own form (`heavyMass P 0 n π_A ≥ π_A` at
every `n` with `p_n = strataSum P 0 n 1 > 0`). -/
theorem witness_tiedBranchGrammar_tie_heavyMass_ge :
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P),
        tiedBranchGrammar.IsPositiveLaw P → tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) = tiedBranchGrammar.derivationMeasure P hPp
            0 →
      (∀ n : ℕ, 2 ≤ n →
        (Pm : Measure (tiedBranchGrammar.Derivation 0))
            {τ | DerivationLaw.nodeCount τ = n ∧ 0 < τ.visitCount 2} =
          ENNReal.ofReal ((1 - πA) * (a ^ (n - 2) * (1 - a))) ∧
        (Pm : Measure (tiedBranchGrammar.Derivation 0))
            {τ | DerivationLaw.nodeCount τ = n ∧ τ.visitCount 2 = 0} =
          ENNReal.ofReal (πA * (a ^ (n - 2) * (1 - a)))) ∧
      (∀ n : ℕ,
        (Pm : Measure (tiedBranchGrammar.Derivation 0))
            {τ | DerivationLaw.nodeCount τ = n ∧ τ.visitCount 2 = 0} =
          ENNReal.ofReal πA *
            (Pm : Measure (tiedBranchGrammar.Derivation 0))
              {τ | DerivationLaw.nodeCount τ = n}) ∧
      ∀ n : ℕ, 0 < tiedBranchGrammar.strataSum P 0 n 1 →
        ENNReal.ofReal πA ≤ tiedBranchGrammar.heavyMass P 0 n πA := by
  exact fun _ _ h0 h1 ha0 ha1 _ hPp hPpos hPsub hS hA hB Pm hPm =>
    TiedBranchSize.tie_heavy_share h0 h1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm

/-- **E-V-36, witness: linear cost below the threshold** (V.36, with V.22, V.24(h)). On V.22's
grammar at `a = b`, with start row `(π_A, π_B)`, `π_A ∈ (0, 1)`: by V.24(h) every stage law at count
`N` has expected size at least `π_A (1 − 1/e) N / 16` whenever `δ < π_A (e − 1)/(8e)`: at the tie
the sweep's cost is linear for every budget below that threshold, whatever the start row. Above that
threshold the answer depends on the repeat measure: at the exact measure the cost stays linear for
`δ < π_A` and is logarithmic for `δ ≥ π_A` (`witness_tiedBranchGrammar_tie_sweep_linear`,
`witness_tiedBranchGrammar_tie_sweep_exact_log`), and at the collision measure it is linear at every
budget (`witness_tiedBranchGrammar_tie_sweep_collision`).

Reading: the skeleton and the base are `witness_tiedBranchGrammar_tie_heavyMass_ge`'s (every
`π_A, a ∈ (0, 1)`); the sweep (`CappedRamp.stageLaws RatioCap.size` over any repeat measure `R`, as
V.24(h) holds at every repeat measure; `δ > 0`, `η > 0`, any clock with slack) and "every stage law
at count `N`" are read exactly as in `ratioCap_stageLaws_heavy_size_floor`: stage `j`'s law,
computed at `N = N_{j+1}`, has expected size (`lawMeanSize`) at least `π_A (1 − 1/e) N_{j+1} / 16`;
the constants are those of E-V-24(h) at `θ = ε = π_A`. "Whatever the start row" is the quantifier
over `π_A`. -/
theorem witness_tiedBranchGrammar_tie_lawMeanSize_linear :
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P),
        tiedBranchGrammar.IsPositiveLaw P → tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) = tiedBranchGrammar.derivationMeasure P hPp
            0 →
      ∀ R : RepeatMeasure (tiedBranchGrammar.Derivation 0),
      ∀ δ : ℝ, 0 < δ → δ < πA * (Real.exp 1 - 1) / (8 * Real.exp 1) →
      ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∀ j : ℕ, ENNReal.ofReal (πA * (1 - Real.exp (-1)) * N (j + 1) / 16) ≤
          lawMeanSize tiedBranchGrammar 0
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N j) := by
  exact fun _ _ h0 h1 ha0 ha1 _ hPp hPpos hPsub hS hA hB Pm hPm R _ hδ hδε _ hη _ _ hN j =>
      Skeleton.ratioCap_stageLaws_heavy_size_floor
      TiedBranchWitness.skeleton_productive hPp hPpos hPsub CappedRamp.RatioCap.size Pm hPm R
      TiedBranchSize.not_isAcyclicBelow_zero h0 h0 (TiedBranchSize.tie_heavy_share h0 h1 ha0 ha1
      hPp hPpos hPsub hS hA hB Pm hPm).2.2 hδ hδε hη hN j

/-! ### V.27(e) with V.D15's certified bracket, V.29(c)'s root clause, V.17(c′) at the exact
measure

Conventions as in the earlier section (base, clock, stage, history, `F_𝒥(P)`, the ramp) with
any repeat measure `R : RepeatMeasure` on `Der(s)` (V.D13(b)); the exact measure is
the library `Ramp.exactMeasure` (V.D13(c)), named here `exactR G s`.
-/

section CertifiedReadings

open scoped NNReal

/-- **The exact measure on `Der(s)`** (an abbreviation of library objects, local to this file): the
repeat measure `Ramp.exactMeasure` whose reading is the expected repeat fraction itself (V.D13(c)),
on the derivations from `s`. -/
noncomputable abbrev exactR {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    RepeatMeasure (G.Derivation s) :=
  Ramp.exactMeasure

/-- **E-V-27(e)** (V.27(e), with V.D13(d), V.D15). Certified readings. For every
base law `P` (any probability law on `Der(s)`), repeat measure, stage, history, strength and
`𝒥 ∈ ℕ ∪ {∞}`: if a certified reading `ℛ̲ ≤ ℛ(N; Q_{λ̂,𝒥}) ≤ ℛ̄` at `Q_{λ̂,𝒥}` has `ℛ̄ ≤ δ`, then
`Q_{λ̂,𝒥}` meets the budget and its relative entropy from the base exceeds that of every member of
`F_𝒥(P)` meeting the budget by at most `λ̂ (N/n_j)(δ − ℛ̲)` (the minimisation at `λ̂`). If a length
law `q̃` on the classes of `F_𝒥(P)` meets the stationarity form up to a residual,
`q̃_n = p_n exp(−λ ς_n(q̃) + e_n)/Z̃` with `|e_n| ≤ ε` for every class, its member `Q̃` has
`KL(Q̃ ‖ Q_{λ,𝒥}) ≤ 2ε` (the two minimisations). With V.D15's certified strength bracket: at every
`𝒥`, if `ℛ̲ > δ` at `Q_{λ_lo,𝒥}` and `ℛ̄ ≤ δ` at `Q_{λ_hi,𝒥}`, then `λ_lo < λ_j(𝒥) ≤ λ_hi`.

Reading: the base law is any probability measure `Pm` on `Der(s)`; clock, stage, history as in the
section conventions; the repeat measure is any `R`; the budget `δ` is any real; a certified reading
is any pair of reals `lo ≤ ℛ(N; Q) ≤ hi` (how such a pair is computed is not modelled);
`N = N (j + 1)` and `n_j = nj` (at least one draw on a slack clock), the bound `λ̂ (N/n_j)(δ − ℛ̲)`
read in `ℝ` and added in `[0, ∞]`; the residual form is the stationarity form of
`Ramp.IsStationaryForm` with an additive error `e c`, `|e c| ≤ ε`, on every class `c` of positive
base mass of `truncatedSize nodeCount J`, the staleness read at `Q̃` (bound as `Qt`, a member of
`F_𝒥(P)`); the bracket of V.D15 is stated with the true readings (`ℛ(N; Q_{λ_lo,𝒥}) > δ`, which
`ℛ̲ > δ` implies, and `ℛ(N; Q_{λ_hi,𝒥}) ≤ δ`, which `ℛ̄ ≤ δ` implies) at every `𝒥`, `λ_j(𝒥)` the
least strength `Ramp.leastStrength` (in `[0, ∞]`).

Widened: productivity, preconditioning, a base law given by strictly positive, subcritical rows,
`0 < δ < 1`, `ε ≥ 0` and `𝒥 ≠ ∞` are not assumed. -/
theorem stageProjection_certifiedReadings {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) (J : ℕ∞) (δ : ℝ) :
    (∀ (lam : ℝ≥0) (lo hi : ℝ),
      lo ≤ R.reading hist
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
            Measure (G.Derivation s)) nj →
      R.reading hist
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
            Measure (G.Derivation s)) nj ≤ hi → hi ≤ δ →
        R.reading hist
            (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
              Measure (G.Derivation s)) nj ≤ δ ∧
        ∀ Q : Measure (G.Derivation s),
          ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q →
          R.reading hist Q nj ≤ δ →
          InformationTheory.discreteRelEntropy
              (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
                Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
            InformationTheory.discreteRelEntropy Q (Pm : Measure (G.Derivation s)) +
              ENNReal.ofReal (lam * ((N (j + 1) : ℝ) / nj) * (δ - lo))) ∧
    (∀ (lam : ℝ≥0) (ε : ℝ), ∀ Qt : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Qt →
      (∃ Z : ℝ, 0 < Z ∧ ∃ e : ℕ∞ → ℝ, (∀ c, |e c| ≤ ε) ∧ ∀ c : ℕ∞,
        (Pm : Measure (G.Derivation s))
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c}) ≠ 0 →
        (Qt (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c})).toReal =
          ((Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J ⁻¹' {c})).toReal *
            Real.exp (-((lam : ℝ) * (Ramp.staleness (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) R hist Qt nj
              c).toReal) + e c) / Z) →
      InformationTheory.discreteRelEntropy Qt
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
            Measure (G.Derivation s)) ≤ ENNReal.ofReal (2 * ε)) ∧
    (∀ lo hi : ℝ≥0,
      δ < R.reading hist (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R
        hist nj lo : Measure (G.Derivation s)) nj →
      R.reading hist (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R
        hist nj hi : Measure (G.Derivation s)) nj ≤ δ →
      (lo : ℝ≥0∞) < Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ ∧
        Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ ≤ hi) := by
  exact Ramp.stageProjection_certifiedReadings Pm
    DerivationLaw.nodeCount R hN hhist hnj J δ

/-- **E-V-29(c), the root clause** (V.29(c), with V.D16). For every base law `P`
(any probability law on `Der(s)`), repeat measure, stage, history, `λ ≥ 0` and `𝒥 ≥ 1`: when some
attainable size lies below `𝒥`, any `x₀ ≥ 1` with
`ln x₀ ≥ Ψ_𝒥(λ, x₀) := KL(q′ ‖ P) + λ Σ_{n<𝒥} q′_n s_n(x₀)`, `s_n(x)` the root of
`s = h_n + (n_j − 1) P̄_n x e^{−λ s}`, is at least `κ_𝒥(λ)` (`ln x − Ψ_𝒥(λ, x)` increases in `x`),
and so is such an `x₀` computed from upper brackets of `h_n` and `P̄_n`: either may stand for
`κ_𝒥(λ)`.

Reading: the base law is any probability measure `Pm` on `Der(s)`; clock, stage, history as in the
section conventions; the repeat measure is any `R`; "some attainable size lies below `𝒥`" is
`P(|τ| < 𝒥) ≠ 0` (`hbelow`); `q′` is the size law of `Q_{λ,𝒥}` conditioned below `𝒥`
(`Ramp.belowLevelLaw`), `h_n` the history's staleness `Ramp.historyStaleness`, `P̄_n` the collision
rate `Ramp.sizeCollisionRate`; `Ψ_𝒥(λ, x)` is `Ramp.rootPotential` at brackets `hb n ≥ h_n`,
`πb n ≥ P̄_n` (`n < 𝒥`; the exact values are the brackets `hb = h`, `πb = P̄`), with `s_n(x)` the
library `Ramp.stalenessRoot`; `κ_𝒥(λ)` is `Ramp.rampRatioBound` (in `[0, ∞]`), compared with `x₀` in
`[0, ∞]`. "Either may stand for `κ_𝒥(λ)`" — the bounds of V.29(c) with `x₀` in place of `κ_𝒥(λ)` —
follows by monotonicity and is not restated. The parenthesis gives the reason and is not part of the
theorem.

Widened: productivity, preconditioning and a base law given by strictly positive, subcritical rows
are not assumed. -/
theorem stage_rampRatioBound_le_of_rootPotential_le {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : Occupancy.DrawFamily (G.Derivation s) (Fin j))
    (hhist : hist = StageClock.earlierStages N law j)
    (nj : ℕ) (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) (lam : ℝ≥0) (J : ℕ)
    (hbelow : (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ < J} ≠ 0) :
    ∀ hb πb : ℕ → ℝ,
      (∀ n < J, (Ramp.historyStaleness (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount R hist nj n).toReal ≤ hb n) →
      (∀ n < J, (Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
        DerivationLaw.nodeCount n).toReal ≤ πb n) →
      ∀ x₀ : ℝ, 1 ≤ x₀ →
        Ramp.rootPotential Pm DerivationLaw.nodeCount R hist nj lam J hb πb x₀ ≤
          Real.log x₀ →
        Ramp.rampRatioBound Pm DerivationLaw.nodeCount R hist nj lam J ≤
          ENNReal.ofReal x₀ := by
  exact Ramp.stage_rampRatioBound_le_of_rootPotential_le Pm
    DerivationLaw.nodeCount R hN law j hist hhist nj hnj lam J hbelow

/-- **E-V-29, the per-size bound read from the ratio system** (V.D16, with V.29(c)). At a size
`n < 𝒥` of positive base mass, `e^{λ(h_n + (n_j − 1)·P̄_n/p_n)}/p_n`, the term whose minimum over
the sizes is `κ°_𝒥(λ)`, is the supremum, and a maximum, of the system that defines the ramp's ratio
bound `κ_𝒥(λ)`, with the point mass at `n` in the place of the ramp's size law.

Reading: the system is the one in the definition of `Ramp.rampRatioBound`: the `x ≥ 1` for which
some reals `s_k ∈ [0, h_k + (m − 1)·P̄_k·x·e^{−λ s_k}]` (`k < J`) have
`ln x ≤ Σ_{k<J} q_k ln(q_k/p_k) + λ Σ_{k<J} q_k s_k`; here `q_k` is `1` at `k = n` and `0`
elsewhere. `h_k` is `Ramp.historyStaleness`, `P̄_k` is `Ramp.sizeCollisionRate`, both read by
`toReal`; the term is `CappedRamp.sizeRatioTerm`, and `κ°_𝒥` is its infimum,
`CappedRamp.sizeRatioBound`.

Widened: at every probability law `Pm` on `Der(s)` and every history. -/
theorem isGreatest_ratioSystem_pointMass {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (Pm : ProbabilityMeasure (G.Derivation s)) (R : RepeatMeasure (G.Derivation s)) {ι : Type*}
    (hist : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ) (lam : ℝ≥0) (J n : ℕ) (hn : n < J)
    (hp : (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0) :
    IsGreatest {x : ℝ | 1 ≤ x ∧ ∃ sr : ℕ → ℝ, (∀ k < J, 0 ≤ sr k ∧
        sr k ≤ (Ramp.historyStaleness (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount
              R hist m k).toReal +
          ((m - 1 : ℕ) : ℝ) * (Ramp.sizeCollisionRate (Pm : Measure (G.Derivation s))
              DerivationLaw.nodeCount k).toReal * x * Real.exp (-(lam * sr k))) ∧
      Real.log x ≤ ∑ k ∈ Finset.range J, (if k = n then 1 else 0 : ℝ) *
          Real.log ((if k = n then 1 else 0 : ℝ) /
            ((Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {k})).toReal) +
        lam * ∑ k ∈ Finset.range J, (if k = n then 1 else 0 : ℝ) * sr k}
      (CappedRamp.sizeRatioTerm Pm DerivationLaw.nodeCount R hist m lam n) := by
  exact CappedRamp.isGreatest_ratioSystem_pointMass Pm DerivationLaw.nodeCount R hist m lam hn hp

/-- **E-V-17(c′) at the exact measure** (V.17(c′), with V.D13(c), V.29(c)). Run
the sweep at the exact measure on a base with a cyclic component reachable from `s`. The stage
law's largest density ratio against the base is at most `e^{λ_j}` (the exact measure's gradient
bound is `1`), so `ζ_j ≤ β(1 + λ_j/ln n̲_j) + ln Y_β(P)/ln n̲_j` for every `β ∈ (β*(P), 1]`; and
the same holds with `λ_j` in place of `D_∞(μ_j‖P)`: `ζ_j → 1` only if
`liminf_j λ_j/ln n̲_j ≥ (1 − β*(P))/β*(P)` when `β*(P) > 0`, and only if `λ_j/ln n̲_j → ∞` when
`β*(P) = 0`.

Reading: as `lawStageExponent_stageLaws_le_maxDensityRatio` and
`maxDensityRatio_of_tendsto_lawStageExponent_of_derivations`, at the repeat measure `exactR G s`
(`Ramp.exactMeasure`, whose reading is `rep`, V.D13(c)); `λ_j` is `sweepStrength` at that measure,
read through `toReal` (finite along the sweep with a cyclic reach); the `liminf` in eventual form
and `→ ∞` as `Tendsto … atTop atTop`, as in
`maxDensityRatio_of_tendsto_lawStageExponent_of_derivations`.

Widened: preconditioning and the bound `δ < 1` are not assumed. -/
theorem exactMeasure_lawStageExponent_le_strength {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    (∀ j : ℕ, RepeatPenalty.maxDensityRatio
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount (exactR G s) δ η N j :
            Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
        ENNReal.ofReal (Real.exp (sweepStrength G s Pm (exactR G s) δ η N j).toReal)) ∧
    (∀ (j : ℕ) (β : ℝ), G.discoveryExponent P s < β → β ≤ 1 →
      StageClock.lawStageExponent N
          (CappedRamp.stageLaws CappedRamp.RatioCap.size
              Pm DerivationLaw.nodeCount (exactR G s) δ η N) j ≤
        β * (1 + (sweepStrength G s Pm (exactR G s) δ η N j).toReal /
            Real.log (StageClock.certifiedLength N j)) +
          Real.log (G.poweredSum P β s).toReal / Real.log (StageClock.certifiedLength N j)) ∧
    (Tendsto (StageClock.lawStageExponent N
        (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount (exactR G s) δ η N)) atTop
        (𝓝 1) →
      (0 < G.discoveryExponent P s →
        ∀ c : ℝ, c < (1 - G.discoveryExponent P s) / G.discoveryExponent P s →
          ∀ᶠ j : ℕ in atTop, c ≤ (sweepStrength G s Pm (exactR G s) δ η N j).toReal /
            Real.log (StageClock.certifiedLength N j)) ∧
      (G.discoveryExponent P s = 0 →
        Tendsto (fun j : ℕ => (sweepStrength G s Pm (exactR G s) δ η N j).toReal /
          Real.log (StageClock.certifiedLength N j)) atTop atTop)) := by
  exact ⟨fun j =>
    CappedRamp.maxDensityRatio_stageLaws_exactMeasure_le_of_derivations hG hPp hPpos hPsub
    CappedRamp.RatioCap.size Pm hPm hcyc hN hδ hη j, fun j β h₁ h₂ =>
    CappedRamp.lawStageExponent_stageLaws_exactMeasure_le_of_derivations hG hPp hPpos
    hPsub CappedRamp.RatioCap.size Pm hPm hcyc hN hδ hη j β h₁ h₂, fun hζ =>
    CappedRamp.strength_of_tendsto_lawStageExponent_exactMeasure_of_derivations hG hPp
    hPpos hPsub CappedRamp.RatioCap.size Pm hPm hcyc hN hδ hη hζ⟩

end CertifiedReadings

/-! ### Laps — V.37–V.44, V.46–V.49

Standing (V.D20–V.D26; the module docstring's section on Laps): an admissible grammar on
`{V : Type}` (the Laps objects live in `Type`) with start `s`, a base `P` (proper, strictly
positive, subcritical), a setting `σ : Laps.DecoratedSkeleton G` (a minimum and a positive width per
cyclic component, a switch), the forced law `σ.forcedLaw P hPp s`. -/

section Laps

/-- **The base setting** (an abbreviation local to this file, V.D20): minimum `0` and width `1` on
every cyclic component, switch off. The lap sweep's search starts from it at stage `0` (V.D24);
V.37(e) says its forced law is the base's. It is named in the statement of `forcedLaw_unforced`; it
is the library `Laps.DecoratedSkeleton.unforced`. -/
abbrev baseSetting {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) :
    Laps.DecoratedSkeleton G := Laps.DecoratedSkeleton.unforced G

/-- **A forced-stay copy of a component** (an abbreviation, local to this file, of the library
`Laps.IsForcedStayAt`, V.D20): a rule-and-label `⟨R, ℓ⟩` of the decorated skeleton whose rule lies
in `C`, is an exit rule (`Laps.IsCyclicExitRule`) and carries a positive remaining count. -/
abbrev IsForcedStayAt {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (C : Finset V) (x : Σ _ : V, σ.Label) : Prop :=
  Laps.IsForcedStayAt σ C x

open Classical in
/-- **The forced stays above a node** (a definition local to this file): the number of steps of the
path from the root of a labelled derivation to the node `k` (`DerivationNodes.Node.path`, which
records each step's parent copy) whose parent copy is a forced-stay copy of `C`
(`IsForcedStayAt`). -/
noncomputable def forcedStaysAbove {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (C : Finset V) {x : Σ _ : V, σ.Label}
    {u : σ.replicate.Derivation x} (k : DerivationNodes.Node u) : ℕ :=
  (k.path.filter fun st => decide (IsForcedStayAt σ C st.1.1)).length

/-- **The stays at the exit rules of a component in a derivation** (a definition local to this
file): the number of nodes of a derivation of `G` whose rule is an exit rule of `C` and which apply
a stay (`Condensation.IsStay`). From an entry into a no-choice component this is V.39(c)'s
*forced-stay count of the entry*: the drawn minimum plus the caller's overrun. -/
noncomputable abbrev exitRulePassCount {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (C : Finset V) {R : V} (τ : G.Derivation R) : ℕ := Laps.exitRulePassCount G C τ

/-- **The exit rules of a component** `g_C` (local to this file, V.39(c)): the number of rules of
`C` that are exit rules. On a no-choice component (every rule one stay with one in-component child)
the component is one cycle and these are the exit rules on it. -/
noncomputable abbrev exitRuleCount {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (C : Finset V) : ℕ := Laps.exitRuleCount G C

/-- **The head-exact measure's per-derivation gradient** (a definition local to this file, V.D22):
at a finite head `H`, the exact measure's gradient (`Ramp.exactGradient`) on the head and the
collision measure's (`Ramp.collisionGradient`) off it, read at the derivation's mass profile `h`,
the stage's draws `m` and the candidate mass `q`. -/
noncomputable abbrev headExactGradient {T : Type*} [DecidableEq T] (H : Finset T) (τ : T)
    (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) : ℝ := Ramp.headExactGradient H τ h m q

/-- **Witness skeleton of V.39(b), (c)** (local to this file): rules `A = 0`, `B = 1`;
`A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` (productions `0`, `1` in the order written). One cyclic component
`{A, B}`, both rules exit rules, no choice. -/
abbrev coarsestMergeStartGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p.val = 0 ∧ S ≠ R then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-! #### V.37 — the forced law -/

/-- **E-V-37(a), the skeleton is finite** (V.37(a)). The decorated skeleton is
finite: every count is at most `max_C (L_C + W_C − 1)`.

Reading: the decorated skeleton's rules are `Σ _ : V, σ.Label` with `σ.Label = Fin (K + 1) × Bool`
and `K = σ.bound = max_C (L_C + W_C − 1)` (`Laps.DecoratedSkeleton.bound`); finiteness is a `Finite`
instance and the count bound is by definition. -/
theorem decoratedSkeleton_finite_count_le_bound {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (σ : Laps.DecoratedSkeleton G) :
    Finite (Σ _ : V, σ.Label) ∧
    (∀ C : G.CycComponent, σ.minimum C + σ.width C - 1 ≤ σ.bound) ∧
    ∀ v : σ.Label, (v.1 : ℕ) ≤ σ.bound := by
  exact ⟨inferInstance, fun C => Nat.sub_le_of_le_add (σ.minimum_add_width_le C), σ.count_le_bound⟩

/-- **E-V-37(a), the rows are a proper law** (V.37(a)). The decorated skeleton's rows
are a proper law on the replicating duplication, and on the decorated skeleton (the masked
duplication) a proper, strictly positive law.

Reading: the rows `σ.rows P` on `σ.replicate` (zero off the allowed productions) and their
restriction `σ.maskedRows P` to the skeleton `σ.skeleton`; Laps draws from them, and their door
share vector is `σ.installedShares` (`chart_installedShares_eq_maskedRows_unique`), a theorem's
object, never formed. -/
theorem isProperLaw_rows_isPositiveLaw_maskedRows {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (σ : Laps.DecoratedSkeleton G) :
    σ.replicate.IsProperLaw (σ.rows P) ∧ σ.skeleton.IsProperLaw (σ.maskedRows P) ∧
      σ.skeleton.IsPositiveLaw (σ.maskedRows P) := by
  exact ⟨Laps.DecoratedSkeleton.isProperLaw_rows hPp.1,
    Laps.DecoratedSkeleton.isProperLaw_maskedRows hPp.1,
    Laps.DecoratedSkeleton.isPositiveLaw_maskedRows hPpos⟩

/-- **E-V-37(a), subcriticality transfers** (V.37(a)). At every base and every
setting the decorated skeleton's rows are subcritical: every remaining count falls strictly at every
forced stay and starts at most `K`; between forced stays the walk inside a component is the caller's
on its exit-free rules, which reaches an exit rule or leaves in finitely many nodes in expectation;
the reach-a-component label walks down the acyclic condensation; below every count the caller's law
is subcritical.

Reading: subcriticality is `IsSubcriticalLaw` (spectral radius of the mean matrix below one) of
`σ.rows P` on `σ.replicate` — the form `Laps.DecoratedSkeleton.forcedLaw` reads — and of
`σ.maskedRows P` on `σ.skeleton` — the form `chart_installedShares` reads. The duplication carries
copies no derivation reaches (a nonzero count on an acyclic rule, the bit on a cyclic one); the
statement covers them. -/
theorem isSubcriticalLaw_rows_and_maskedRows {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) :
    σ.replicate.IsSubcriticalLaw (σ.rows P) ∧ σ.skeleton.IsSubcriticalLaw (σ.maskedRows P) := by
  exact ⟨Laps.DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub,
    Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows hPp hPsub⟩

/-- **E-V-37(a), the forced law** (V.37(a)). At every base and every setting the
forced law is a proper law on `Der(s)` of finite expected size.

Reading: "proper law" is `IsProbabilityMeasure`; the expected size is the expected node count
`lawMeanSize` (defined in this file as `∫⁻ |τ|`), finite. -/
theorem forcedLaw_proper_lawMeanSize_lt_top {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) :
    IsProbabilityMeasure (σ.forcedLaw P hPp s) ∧ lawMeanSize G s (σ.forcedLaw P hPp s) < ⊤ := by
  exact ⟨Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw hPp s
    (Laps.DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub),
    Laps.DecoratedSkeleton.lintegral_nodeCount_forcedLaw_lt_top hPp hPsub s⟩

/-- **E-V-37(a), the pricing output** (V.37(a), V.D20). For every family (every
charge positive on the active productions of the admissible grammar), the pricing output of the
decorated skeleton at the lifted charge and at the door share vector `σ.installedShares γ P` (the
chart's read-off) is the decorated skeleton's rows, which Laps draws from (the door share vector is
this theorem's object, never formed); and it is exactly one share vector: the only share vector of
the skeleton whose pricing output at the lifted charge is the decorated skeleton's rows.

Reading: the family's charge is `γ` with `G.IsAdmissibleGrammar s γ`; the lifted charge is
`σ.liftedCharge γ`; the chart is `Skeleton.chart` of the skeleton; "exactly one share vector"
is `∃!` of a share vector (`IsShareVector`) charting to `σ.maskedRows P` (as
`counterLaw_safe_existsUnique_chart` states it), together with the identification of the door share
vector: every such share vector is `σ.installedShares γ P`. -/
theorem chart_installedShares_eq_maskedRows_unique {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G) :
    σ.skeleton.chart (σ.liftedCharge γ) (σ.installedShares γ P) = σ.maskedRows P ∧
    (∃! w : σ.skeleton.ProdFun, σ.skeleton.IsShareVector w ∧
      σ.skeleton.chart (σ.liftedCharge γ) w = σ.maskedRows P) ∧
    ∀ m : σ.skeleton.ProdFun, σ.skeleton.IsShareVector m →
      σ.skeleton.chart (σ.liftedCharge γ) m = σ.maskedRows P → m = σ.installedShares γ P := by
  exact ⟨Laps.DecoratedSkeleton.chart_installedShares hadm.charge_pos hPpos
      (Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows hPp hPsub),
    existsUnique_chart_eq_of_isSubcriticalLaw
      (ImportedLaw.productive_of_importable
        (σ.isPositiveCharge_liftedCharge hadm.charge_pos)
        (Laps.DecoratedSkeleton.isProperLaw_maskedRows hPp.1)
        (Laps.DecoratedSkeleton.isPositiveLaw_maskedRows hPpos)
        (Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows hPp hPsub))
      (Laps.DecoratedSkeleton.isProperLaw_maskedRows hPp.1)
      (Laps.DecoratedSkeleton.isPositiveLaw_maskedRows hPpos)
      (Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows hPp hPsub)
      (σ.isPositiveCharge_liftedCharge hadm.charge_pos),
    fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq
      (ImportedLaw.productive_of_importable
        (σ.isPositiveCharge_liftedCharge hadm.charge_pos)
        (Laps.DecoratedSkeleton.isProperLaw_maskedRows hPp.1)
        (Laps.DecoratedSkeleton.isPositiveLaw_maskedRows hPpos)
        (Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows hPp hPsub))
      (σ.isPositiveCharge_liftedCharge hadm.charge_pos) hm hc⟩

open Classical in
/-- **E-V-37(b), the fall-back** (V.37(b)). Conditional on reaching a node with
`ℓ = 0` and no label, the subtree is distributed exactly as `P` generates it from that nonterminal
down to the next entry into a cyclic component, each such entry forced by its own range.

Reading: the labelled law is context-free on `σ.replicate`, so the subtree below a node carrying the
copy `⟨R, j⟩` is drawn by the rows from `⟨R, j⟩`; the theorem is stated on those rows. At a spent
copy (`R` cyclic, count `0`) or an unlabelled one (`R` acyclic, bit off): (i) the mass of every
production `p`, summed over its child labels, is `P(p | R)`; (ii) on every allowed production every
child in `R`'s component gets the spent unlabelled copy `(0, false)`, and every child outside it
gets an entry label (`Laps.DecoratedSkeleton.entryFactor` nonzero: its component's window with the
bit off, `(0, false)` at an acyclic child). The law of the subtree itself is
`map_eraseValues_subtreeLaw` and `map_eraseValues_entryCut_pieces`. -/
theorem rows_of_spent_eq_mul_entryFactor {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (P
    : G.ProdFun)
    (hPp : G.IsProperLaw P) (σ : Laps.DecoratedSkeleton G) (R : V) (j : σ.Label)
    (hj : (¬ Condensation.IsAcyclicComponent G R ∧ (j.1 : ℕ) = 0) ∨
      (Condensation.IsAcyclicComponent G R ∧ j.2 = false))
    :
    (∀ p : G.Production R, ∑ c : ReplicatingDuplication.ValueTuple G (fun _ => σ.Label) p,
      σ.rows P ⟨R, j⟩ ⟨p, c⟩ = P R p) ∧
    (∀ e : σ.replicate.Production ⟨R, j⟩, σ.Allowed ⟨R, j⟩ e →
      ∀ o : Σ S, Fin (G.mult R e.1 S),
        (o.1 ∈ Condensation.component G R → ¬ Condensation.IsAcyclicComponent G R →
          e.2 o = ((0 : Fin (σ.bound + 1)), false)) ∧
        (o.1 ∉ Condensation.component G R → σ.entryFactor o.1 (e.2 o) ≠ 0)) ∧
    ∀ (p : G.Production R) (c : ReplicatingDuplication.ValueTuple G (fun _ => σ.Label) p),
      σ.rows P ⟨R, j⟩ ⟨p, c⟩ = P R p * ∏ o : Σ S, Fin (G.mult R p S),
        (if o.1 ∈ Condensation.component G R ∧ ¬ Condensation.IsAcyclicComponent G R then
          (if c o = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
        else σ.entryFactor o.1 (c o)) := by
  exact ⟨Laps.DecoratedSkeleton.sum_rows_of_spent hPp hj,
    fun _ he o => Laps.DecoratedSkeleton.allowed_child_of_spent hj he o,
    Laps.DecoratedSkeleton.rows_apply_of_spent hPp hj⟩

/-- **E-V-37(b), the fall-back as a conditional law** (V.37(b)). Conditional on
reaching a node, the subtree below it is distributed as the labelled law generates it from the
copy at that node, labels forgotten: at a spent copy `⟨R, (0, false)⟩` (count `0`, no label) this
is the law of the rows `rows_of_spent_eq_mul_entryFactor` identifies — `P`'s row with every
in-component child spent and every lower entry given its own window.

Reading: the labelled law is the derivation measure of the decorated skeleton's rows `σ.rows P` on
`σ.replicate` from any copy `y` (the forced law from `s` is a weighted sum of these over the start
labels, `Laps.DecoratedSkeleton.forcedLaw`); a node is named by its labelled root path `π`
(`Skeleton.nodeAtEvent`), of positive probability; the conditional law of the subtree there is
`Skeleton.subtreeLaw`; "labels forgotten" is the image under `ReplicatingAnnotation.eraseValues`.
The theorem is stated at every path, not only at one ending at a spent copy (the end copy
`DerivationNodes.pathEnd y π` is free); at a spent copy it is the fall-back, read with
`rows_of_spent_eq_mul_entryFactor`. The refinement "down to the next entry into a cyclic component"
is `map_eraseValues_singleton_eq_nodeProd_entryCut_mul` below. -/
theorem map_eraseValues_subtreeLaw {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (σ : Laps.DecoratedSkeleton G) (y : Σ _ : V, σ.Label)
    (π : List (DerivationNodes.Stepdata σ.replicate))
    (h : σ.replicate.derivationMeasure (σ.rows P) (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1) y
      (σ.replicate.nodeAtEvent y π) ≠ 0) :
    Measure.map (fun u => ReplicatingAnnotation.eraseValues u)
        (σ.replicate.subtreeLaw
          (σ.replicate.derivationMeasure (σ.rows P)
            (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1) y) π) =
      Measure.map (fun u => ReplicatingAnnotation.eraseValues u)
        (σ.replicate.derivationMeasure (σ.rows P) (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1)
          (DerivationNodes.pathEnd y π)) := by
  exact ReplicatingAnnotation.map_eraseValues_subtreeLaw _ _ y π h

open Classical in
/-- **E-V-37′, the fall-back down to the next entry** (V.37′). Below a node with
`ℓ = 0` and no label, the mass of a derivation is `P`'s product over its entry cut (the part down
to the next entries into cyclic components) times, at each hole, the forced mass of the piece below
it from that entry, drawn from the entry's own range.

Reading: the law below the node is the labelled law from its copy `⟨T, j⟩` with labels forgotten
(the right-hand side of `map_eraseValues_subtreeLaw`, which identifies it with the conditional law
of the subtree at any node carrying that copy); "`ℓ = 0` and no label" is `hj` (count `0` at a
cyclic rule, bit off at an acyclic one), as in `rows_of_spent_eq_mul_entryFactor`. The cut is
`Condensation.entryCut τ` with pieces `Condensation.entryPieces τ`; a hole is an entry into a cyclic
component other than its parent's, or a terminal leaf (whose forced mass is one). The forced law
from a cyclic rule `S` draws its start label from `S`'s entry window
(`Laps.DecoratedSkeleton.startLaw`), which is "forced by its own range". -/
theorem map_eraseValues_singleton_eq_nodeProd_entryCut_mul {V : Type} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) (T : V) (j : σ.Label)
    (hj : (¬ Condensation.IsAcyclicComponent G T ∧ (j.1 : ℕ) = 0) ∨
      (Condensation.IsAcyclicComponent G T ∧ j.2 = false))
    (τ : G.Derivation T) :
    Measure.map
        (fun u : σ.replicate.Derivation ⟨T, j⟩ =>
          (ReplicatingAnnotation.eraseValues u : G.Derivation T))
        (σ.replicate.derivationMeasure (σ.rows P) (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1)
          ⟨T, j⟩) {τ} =
      ENNReal.ofReal ((Condensation.entryCut τ).nodeProd P) *
        ∏ S, ∏ s : (Condensation.entryCut τ).Hole S,
          σ.forcedLaw P hPp S {Condensation.entryPieces τ S s} := by
  exact Laps.DecoratedSkeleton.map_eraseValues_singleton_eq_nodeProd_entryCut_mul hPp hPsub hj τ

open Classical in
/-- **E-V-37(b), the fall-back as a law on cuts and pieces** (V.37(b)). Below a node
with `ℓ = 0` and no label, the entry cut follows `P`'s law on cut fragments and, given the cut,
the pieces at its holes are independent, the piece at a hole of rule `S` following the forced law
from `S`.

Reading: the law below the node is the labelled law from its copy `⟨T, j⟩` with labels forgotten,
as in `map_eraseValues_singleton_eq_nodeProd_entryCut_mul` (`map_eraseValues_subtreeLaw` identifies
it with the conditional law of the subtree at a node carrying the copy). `P`'s law on cut fragments
is the pushforward of `P`'s derivation law under `Condensation.entryCut`, written through preimages,
`P{τ | entryCut τ = β}` (no measurable structure on fragments is needed). Clause (i): the cut's law
is `P`'s. Clause (ii): for every fragment `β` and every family `A` of sets of derivations indexed by
`β`'s holes, the event "the entry cut is `β` and the piece at every hole lies in its set" (the cut
and its pieces as one filled fragment equal to `⟨β, g⟩` with `g` in the sets) has mass `P{entryCut =
β}` times the product over the holes of the forced masses of the sets: given the cut, the pieces are
independent with these marginals. Stated at every fragment `β` (a fragment not of the cut's kind
gives both sides zero). -/
theorem map_eraseValues_entryCut_pieces {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) (T : V) (j : σ.Label)
    (hj : (¬ Condensation.IsAcyclicComponent G T ∧ (j.1 : ℕ) = 0) ∨
      (Condensation.IsAcyclicComponent G T ∧ j.2 = false))
    (β : BlockLift.Fragment G T) :
    Measure.map
        (fun u : σ.replicate.Derivation ⟨T, j⟩ =>
          (ReplicatingAnnotation.eraseValues u : G.Derivation T))
        (σ.replicate.derivationMeasure (σ.rows P) (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1)
          ⟨T, j⟩) {τ | Condensation.entryCut τ = β} =
      G.derivationMeasure P hPp T {τ | Condensation.entryCut τ = β} ∧
    ∀ A : ∀ S, β.Hole S → Set (G.Derivation S),
      Measure.map
          (fun u : σ.replicate.Derivation ⟨T, j⟩ =>
            (ReplicatingAnnotation.eraseValues u : G.Derivation T))
          (σ.replicate.derivationMeasure (σ.rows P)
            (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1) ⟨T, j⟩)
          {τ | ∃ g : ∀ S, β.Hole S → G.Derivation S, (∀ S s, g S s ∈ A S s) ∧
            (⟨Condensation.entryCut τ, Condensation.entryPieces τ⟩ :
              BlockLift.FragmentFilling G T) = ⟨β, g⟩} =
        G.derivationMeasure P hPp T {τ | Condensation.entryCut τ = β} *
          ∏ S, ∏ s : β.Hole S, σ.forcedLaw P hPp S (A S s) := by
  exact Laps.DecoratedSkeleton.map_eraseValues_entryCut_pieces hPp hPsub hj β

/-- **E-V-37(c), the chain** (V.37(c)). Every entry with drawn minimum `m` has a path
with exactly `m` forced stays (the continuations), and every path from the entry has at most `m`
forced stays.

Reading: on a labelled derivation `u` of the decorated skeleton with positive likelihood under the
rows (so every production applied is allowed); an *entry* into the cyclic component `C` is a node
`n` whose base rule is in `C` and whose parent (if any) has its base rule outside `C`; the drawn
minimum is `n`'s count; the theorem holds at every node `n` whose base rule is in `C`, the entries
among them, with `n`'s remaining count for `m`; a *forced stay* is a forced-stay copy of `C`
(`IsForcedStayAt`); the forced stays of the path from `n` to a node `k` of the sub-derivation at `n`
are counted at the parents along it (`forcedStaysAbove`, the node `k` itself excluded; a forced-stay
copy always has a child, so the count including `k` is bounded as well). -/
theorem spine_forcedStays {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (P : G.ProdFun)
    (σ : Laps.DecoratedSkeleton G) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    {x : Σ _ : V, σ.Label} (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0)
    (n : DerivationNodes.Node u) (hn : n.rule.1 ∈ C) :
    (∀ k : DerivationNodes.Node n.subtree, forcedStaysAbove σ C k ≤ (n.rule.2.1 : ℕ)) ∧
    ∃ k : DerivationNodes.Node n.subtree, forcedStaysAbove σ C k = (n.rule.2.1 : ℕ) := by
  exact Laps.DecoratedSkeleton.spine_forcedStays hC u hu n hn

/-- **E-V-37(d), the caller's ratios** (V.37(d)). At every rule the allowed
productions are chosen in the caller's ratios.

Reading: at a copy `⟨R, j⟩`, the productions `R` may choose are its kept set
(`Laps.DecoratedSkeleton.keptSet`: the stays at a forced stay, the component-reaching productions
under the bit, every production otherwise); the mass of a production is summed over its child
labels; the ratios are cross-multiplied. -/
theorem decoratedSkeleton_sum_rows_mul_eq {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (P
    : G.ProdFun)
    (hPpos : G.IsPositiveLaw P) (σ : Laps.DecoratedSkeleton G) (R : V) (j : σ.Label)
    (p p' : G.Production R) (hp : p ∈ σ.keptSet R j) (hp' : p' ∈ σ.keptSet R j) :
    (∑ c : ReplicatingDuplication.ValueTuple G (fun _ => σ.Label) p, σ.rows P ⟨R, j⟩ ⟨p, c⟩) *
        P R p' =
      (∑ c : ReplicatingDuplication.ValueTuple G (fun _ => σ.Label) p',
        σ.rows P ⟨R, j⟩ ⟨p', c⟩) * P R p := by
  exact Laps.DecoratedSkeleton.sum_rows_mul_eq hPpos R j hp hp'

/-- **E-V-37(e), the base at zero** (V.37(e)). At `L ≡ 0`, `W ≡ 1`, `sw = off` the
forced law is `P`.

Reading: the setting is `baseSetting G`; `P`'s law is the derivation measure from `s`. -/
theorem forcedLaw_unforced {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) :
    (baseSetting G).forcedLaw P hPp s = G.derivationMeasure P hPp s := by
  exact Laps.DecoratedSkeleton.forcedLaw_unforced hPp hPsub s

/-! #### V.38 — the head-exact measure is a repeat measure (M1)–(M6) -/

/-- **E-V-38(M1), domination** (V.38, V.D13(b)(M1), V.D22). At every finite head and
every history and candidate law, the head-exact measure dominates the exact measure: at the level
of a run's profile and at the level of a stage's reading.

Reading: stated over any countable outcome type with measurable singletons (`Der(s)` is one); a run
is a law profile (`Ramp.IsLawProfile`: probability laws, zeros allowed); the head-exact total is
`Ramp.headExactTotal H p` (`N` times the reading), the exact one `Ramp.profileRepeats p`; the
readings are `headExactReading` and the exact measure's `RepeatMeasure.reading`. -/
theorem exactMeasure_reading_le_headExactReading {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T]
    (H : Finset T) :
    (∀ p : Multiset (Measure T × ℕ), Ramp.IsLawProfile p →
      Ramp.profileRepeats p ≤ Ramp.headExactTotal H p) ∧
    ∀ {κ : Type*} (F : Occupancy.DrawFamily T κ),
      (∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) →
      ∀ (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ),
        (Ramp.exactMeasure : RepeatMeasure T).reading F Q m ≤
          Ramp.headExactReading H F Q m := by
  exact ⟨fun _ hp => Ramp.profileRepeats_le_headExactTotal H hp,
    fun _ hF Q _ m => Ramp.reading_exactMeasure_le_headExactReading hF H Q m⟩

/-- **E-V-38(M2), the separable convex form** (V.38, V.D13(b)(M2)). At a fixed finite head, a stage
of `m` draws from `Q` adds `m` times `Σ_τ ℛ_τ(Q(τ))` with `ℛ_τ(q) = ∫_0^q ℛ′_τ`, the per-derivation
gradient `ℛ′_τ` being the exact measure's on the head and the collision measure's off it, a function
of `Q(τ)` and of the masses the history puts on `τ` (symmetric in the earlier stages: the history is
a multiset); the series `Σ_τ ℛ_τ(Q(τ))` converges; every `ℛ_τ` is convex on `[0, 1]`. So
`N ℛ(N; Q) = headExactTotal H (history) + m Σ_τ ℛ_τ(Q(τ))`, the first term being the history's own
total.

Reading: `ℛ′_τ` is `headExactGradient H τ` at the mass profile `Ramp.massProfile p τ`; the history
is a law profile `p` and the stage the pair `(Q, m)`; the head is fixed (along the sweep the
cumulative head depends on the candidate through its own heavy head, so the form is per head, and no
symmetry in the earlier stages is claimed for the head's membership); the series is a `tsum` in `ℝ`,
read `0` on a divergent family, so its summability is stated beside the formula. -/
theorem headExactTotal_cons_convexOn_integral_and_summable {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T]
    [DecidableEq T] (H : Finset T) :
    (∀ (p : Multiset (Measure T × ℕ)), Ramp.IsLawProfile p →
      ∀ (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ),
        (Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal,
          headExactGradient H τ (Ramp.massProfile p τ) m u) ∧
        Ramp.headExactTotal H ((Q, m) ::ₘ p) =
          Ramp.headExactTotal H p + m * ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal,
            headExactGradient H τ (Ramp.massProfile p τ) m u) ∧
    ∀ (τ : T) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ), Ramp.IsMassProfile h →
      ConvexOn ℝ (Set.Icc 0 1) fun q : ℝ => ∫ u in (0 : ℝ)..q, headExactGradient H τ h m u := by
  exact Ramp.headExactTotal_cons_convexOn_integral_and_summable H

/-- **E-V-38(M3), a bounded gradient** (V.38, V.D13(b)(M3)). The per-derivation
gradient is continuous and nondecreasing on `[0, 1]`, with `0 ≤ ℛ′_τ ≤ Λ` for a constant `Λ` of
the stage, and `ℛ′_τ(q) > 0` for `q > 0` when the stage has at least two draws.

Reading: `ℛ′_τ = headExactGradient H τ` over a mass profile (masses at most one); the gradient
bound is `Λ = max 1 (Ramp.collisionGradBound p m)` (the exact gradient is at most `1`,
the collision gradient at most the run's other draws), over a law profile `p`, at every `τ`. -/
theorem headExactGradient_continuous_monotone_le_max {T : Type*} [MeasurableSpace T] [DecidableEq T]
    (H : Finset T) :
    (∀ (τ : T) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ), Ramp.IsMassProfile h →
      ContinuousOn (headExactGradient H τ h m) (Set.Icc 0 1) ∧
      MonotoneOn (headExactGradient H τ h m) (Set.Icc 0 1) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ headExactGradient H τ h m q) ∧
      (2 ≤ m → ∀ q : ℝ, 0 < q → q ≤ 1 → 0 < headExactGradient H τ h m q)) ∧
    ∀ (p : Multiset (Measure T × ℕ)), Ramp.IsLawProfile p →
      ∀ (m : ℕ) (τ : T) (q : ℝ), 0 ≤ q → q ≤ 1 →
        headExactGradient H τ (Ramp.massProfile p τ) m q ≤
          max 1 (Ramp.collisionGradBound p m) := by
  exact ⟨fun τ h m hh => ⟨(Ramp.continuous_headExactGradient H τ h m).continuousOn,
    Ramp.monotoneOn_headExactGradient H τ hh m,
    fun _ hq => Ramp.headExactGradient_nonneg H τ hh m hq.1 hq.2,
    fun hm _ hq0 hq1 => Ramp.headExactGradient_pos H τ hh hm hq0 hq1⟩,
    fun _ hp m τ _ hq0 hq1 => Ramp.headExactGradient_le_max H hp m τ hq0 hq1⟩

/-- **E-V-38(M4), the history's union bound** (V.38, V.D13(b)(M4)). At mass `0` the
per-derivation gradient is at most the history's expected hits `Σ_{i<j} n_i μ_i(τ)`.

Reading: over a mass profile `h`; the expected hits are `Ramp.profileHits h`. -/
theorem headExactGradient_zero_le {T : Type*} [DecidableEq T] (H : Finset T) (τ : T)
    (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (hh : Ramp.IsMassProfile h) :
    headExactGradient H τ h m 0 ≤ Ramp.profileHits h := by
  exact Ramp.headExactGradient_zero_le H τ hh m

/-- **E-V-38(M5), curvature** (V.38, V.D13(b)(M5)). The per-derivation gradient's
slope is at most `n_j − 1`: `ℛ′_τ(q′) − ℛ′_τ(q) ≤ (n_j − 1)(q′ − q)` for `0 ≤ q ≤ q′ ≤ 1`.

Reading: over a mass profile `h`; `n_j − 1` is the truncated `m − 1`. -/
theorem headExactGradient_sub_le {T : Type*} [DecidableEq T] (H : Finset T) (τ : T)
    (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q q' : ℝ) (hh : Ramp.IsMassProfile h)
    (hq : 0 ≤ q) (hqq' : q ≤ q') (hq' : q' ≤ 1) :
    headExactGradient H τ h m q' - headExactGradient H τ h m q ≤
      ((m - 1 : ℕ) : ℝ) * (q' - q) := by
  exact Ramp.headExactGradient_sub_le H τ hh m hq hqq' hq'

/-- **E-V-38(M6), run consistency as an inequality** (V.38). With the cumulative head, the history
as stage `j + 1` reads it is at most the run's total as stage `j` read it (a derivation that joins
the head is scored exactly from then on, never again by pairs, and `rep_τ ≤ coll_τ`), and the stage
part is a convergent series with a nonnegative sum.

Reading: stage `j` read its stage law `μ` (`μ ∈ reads j`) at the head
`Ramp.stageReadHead reads N j μ` against the history `F`, and its run through the checkpoint has the
profile of `F.extend μ n`; `N_{j+1} ℛ(N_{j+1})` is that run's head-exact total at that head. Stage
`j + 1` reads a candidate `Q` at `stageReadHead reads N (j + 1) Q`, and its history is the same
run's head-exact total at that head (`headExactTotal_cons_convexOn_integral_and_summable`). The
stage part is `Σ_τ ∫_0^{Q(τ)} ℛ′_τ` at the stage's head, a `tsum` in `ℝ` read `0` on a divergent
family, so its summability is stated beside its sign. -/
theorem headExactTotal_stageReadHead_succ_le_and_summable {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T]
    [DecidableEq T] (reads : ℕ → Finset (Measure T)) (N : ℕ → ℕ) (j : ℕ) {κ : Type*}
    (F : Occupancy.DrawFamily T κ) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (μ : Measure T) [IsProbabilityMeasure μ] (n : ℕ) (hμ : μ ∈ reads j)
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    Ramp.headExactTotal (Ramp.stageReadHead reads N (j + 1) Q)
        (F.extend μ n).lawProfile ≤
      Ramp.headExactTotal (Ramp.stageReadHead reads N j μ)
        (F.extend μ n).lawProfile ∧
    (Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      headExactGradient (Ramp.stageReadHead reads N (j + 1) Q) τ
        (Ramp.massProfile (F.extend μ n).lawProfile τ) m u) ∧
    0 ≤ ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      headExactGradient (Ramp.stageReadHead reads N (j + 1) Q) τ
        (Ramp.massProfile (F.extend μ n).lawProfile τ) m u := by
  exact Ramp.headExactTotal_stageReadHead_succ_le_and_summable reads N j F hF μ n hμ Q m

/-- **E-V-38, the budget transfers** (V.38). A law meeting the budget at the head-exact measure
meets it at the exact measure (by the argument of V.31(c), which uses (M1) alone).

Reading: at every finite head, with probability laws in the history and the candidate, a stage of
at least one draw; the exact measure's reading is the expected repeat fraction of the extended
family (`Occupancy.DrawFamily.repeatFraction`). -/
theorem repeatFraction_le_of_headExactReading_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T]
    {κ : Type*} (F : Occupancy.DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (H : Finset T) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : Ramp.headExactReading H F Q m ≤ δ) :
    (F.extend Q m).repeatFraction ≤ δ := by
  exact ((Ramp.reading_exactMeasure F Q (Nat.add_pos_left hm _).ne').symm.trans_le
    ((Ramp.reading_exactMeasure_le_headExactReading hF H Q m).trans hδ))

/-! #### V.39 — what a forced stay does to the heavy derivations -/

/-- **E-V-39, `c_C < 1`** (V.39's standing). The largest mass `c_C` of a caller's
subtree rooted at a nonterminal of a cyclic component is below one.

Reading: `c_C < 1` is read as a uniform bound `c < 1` on `τ.prob P` over the derivations `τ` from
every rule of `C`; the base is a proper, strictly positive law; no start, admissibility or
subcriticality is assumed (every derivation from `C` passes an exit rule of `C`, which has at least
two productions). -/
theorem laps_exists_lt_one_forall_prob_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) :
    ∃ c : ℝ, c < 1 ∧ ∀ R ∈ C, ∀ τ : G.Derivation R, τ.prob P ≤ c := by
  exact Laps.exists_lt_one_forall_prob_le hPp hPpos hC

/-- **E-V-39(a), `c_C < 1` as the largest subtree mass** (V.39's standing). The
largest mass `c_C` of a caller's subtree rooted at a nonterminal of a cyclic component is below one.

Reading: `c_C` is the library `Laps.largestSubtreeMass G P C` (the supremum of `τ.prob P` over the
derivations `τ` from the rules of `C`), the number `E-V-39(a)`'s forced-stay factor and bound read;
the base is a proper, strictly positive law; no start, admissibility or subcriticality is assumed.
The content is that of `laps_exists_lt_one_forall_prob_le` (a uniform `c < 1` bounds the supremum),
so the two carry the same content. -/
theorem largestSubtreeMass_lt_one {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) :
    Laps.largestSubtreeMass G P C < 1 := by
  exact Laps.largestSubtreeMass_lt_one hPp hPpos hC

/-- **E-V-39(a), when the forced-stay factor is below one** (V.39(a)). `f_C < 1`
exactly when every segment has a production chosen with probability below one or a side reference.

Reading: a segment is the library `Laps.Segment G C` (an exit rule, a stay of it — the forced stay
—, an in-component child, the continuation, and the caller's walk from it through exit-free rules of
`C` down to the next exit rule, `Laps.ExitRuleWalk`); `f_C` is `Laps.forcedStayFactor G C P
c_C` (the supremum of the segment masses: the stay row `Laps.stayRow` — the caller's
row restricted to the stays — and the walk's rows, times `c_C` per side reference), at
`c_C = largestSubtreeMass G P C`; "a production below one or a side reference" is
`Laps.Segment.IsLossy`. Base proper and strictly positive, as `largestSubtreeMass_lt_one`. -/
theorem forcedStayFactor_largestSubtreeMass_lt_one_iff {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) :
    Laps.forcedStayFactor G C P (Laps.largestSubtreeMass G P C) < 1 ↔
      ∀ seg : Laps.Segment G C, seg.IsLossy P := by
  exact Laps.forcedStayFactor_lt_one_iff hPp
    (Laps.largestSubtreeMass_nonneg hPp.1 C)
    (Laps.largestSubtreeMass_lt_one hPp hPpos hC)

/-- **E-V-39(a), when the round factor is below one** (V.39(a)). On a productive grammar and at a
proper, strictly positive law, `f_round(c) < 1` exactly when `C` has choice, at every mass
`0 ≤ c < 1` of a side reference.

Reading: a round is `Laps.Round G C`, a chain of `g_C` segments (`Laps.exitRuleCount G C`, the exit
rules of `C`), each at the exit rule the previous segment's walk arrives at; `f_round(c)` is
`Laps.roundFactor G C P c`, the supremum of the round masses at the factor `c` of a side reference;
"`C` has choice" is the negation of `Laps.IsNoChoice G C`, that every rule of `C` has exactly one
stay and that stay has one in-component child. -/
theorem roundFactor_lt_one_iff_not_isNoChoice {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hG : G.Productive) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (C : Finset V) (hC : C ∈ Condensation.cycComponents G) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Laps.roundFactor G C P c < 1 ↔ ¬ Laps.IsNoChoice G C := by
  exact Laps.roundFactor_lt_one_iff_not_isNoChoice hG hPp hPpos hC hc0 hc1

/-- **E-V-39(a), a component with choice: the heaviest mass falls geometrically in the minimum**
(V.39(a)). At minimum `L_C = m`, at any width `W_C` and with the switch in either
position, where no other cyclic component reachable from `C` is forced, every derivation that enters
`C` has forced mass at most `c_C · f_C^m`.

Reading: the setting `σ` has `σ.minimum C = m`, and minimum `0` and width one on every other cyclic
component that a rule of `C` reaches (`Condensation.ReachByStep`); its other ranges are free. The
law is the forced law from `s`; "enters `C`" is: some node of the
derivation carries a rule of `C` (`DerivationNodes.Node`); `c_C` and `f_C` are as in
`forcedStayFactor_largestSubtreeMass_lt_one_iff`; the mass is the forced law's point mass, a sum
over the decorations. Stated for every `m`; when `f_C < 1`
(`forcedStayFactor_largestSubtreeMass_lt_one_iff`) the bound falls geometrically. That `C` is
reachable from `s` is not assumed (an unreachable `C` is entered by no derivation). Where `f_C = 1`,
a rate per round of the exit rules is `forcedLaw_singleton_le_rounds`. That nothing reachable from
`C` is forced is needed (`witness_forcedBelow_exists_lt_forcedLaw`). -/
theorem forcedLaw_singleton_le_spine {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) (σ : Laps.DecoratedSkeleton G) (m : ℕ)
    (hmin : σ.minimum ⟨C, hC⟩ = m)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, Condensation.ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤
      ENNReal.ofReal (Laps.largestSubtreeMass G P C *
        Laps.forcedStayFactor G C P (Laps.largestSubtreeMass G P C) ^ m) := by
  exact Laps.DecoratedSkeleton.forcedLaw_singleton_le_spine_of_below hPp hPsub hC hmin hbelow τ
    hent

/-- **E-V-39(a)′, the per-round rate** (V.39(a)′). At minimum `L_C = m`, at any width `W_C` and with
the switch in either position, where no other cyclic component reachable from `C` is forced, every
derivation that enters `C` has forced mass at most `c_C · f_round ^ ⌊m / g_C⌋`: the heaviest mass
falls geometrically per round of the exit rules.

Reading: the setting, the law, "enters `C`" and `c_C` are as in `forcedLaw_singleton_le_spine`;
`g_C` is `Laps.exitRuleCount G C` (the exit rules of `C`); a round is `Laps.Round G C`, a chain of
`g_C` segments each at the exit rule the previous segment's walk arrives at
(`Laps.ExitRuleWalk.arrival`); on a component with several cycles a round is ANY such chain of
`g_C` segments, whichever cycles it runs along; `f_round` is `Laps.roundFactor G C P c_C`,
the supremum of the round masses (`Laps.SegmentChain.mass`); `⌊m / g_C⌋` is natural floor
division. When `exitRuleCount G C = 0`, `m / 0 = 0` in `ℕ` and the bound degenerates to `c_C`.
Stated for every `m`; the falls are claimed only through `f_round < 1`
(`roundFactor_lt_one_iff`). -/
theorem forcedLaw_singleton_le_rounds {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) (σ : Laps.DecoratedSkeleton G) (m : ℕ)
    (hmin : σ.minimum ⟨C, hC⟩ = m)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, Condensation.ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤
      ENNReal.ofReal (Laps.largestSubtreeMass G P C *
        Laps.roundFactor G C P (Laps.largestSubtreeMass G P C) ^
          (m / Laps.exitRuleCount G C)) := by
  exact Laps.DecoratedSkeleton.forcedLaw_singleton_le_rounds_of_below hPp hPsub hC hmin hbelow τ
    hent

/-- **E-V-39(a)′, the per-forced-stay rate** (V.39(a)′). In the setting of
`forcedLaw_singleton_le_rounds`, when `f_round > 0`, every derivation that enters `C` has forced
mass at most `(c_C / f_round) · (f_round ^ (1 / g_C)) ^ m`: the heaviest mass falls geometrically
per forced stay.

Reading: everything as in `forcedLaw_singleton_le_rounds`; `1 / g_C` is a real exponent
(`Real.rpow`). `f_round < 1` is not a hypothesis: the bound holds for every `0 < f_round`
(`f_round ≤ 1` always, `Laps.roundFactor_le_one`), and is a geometric fall exactly when
`f_round < 1` (`roundFactor_lt_one_iff`). When `exitRuleCount G C = 0`, `1 / (0 : ℝ) = 0`, the rate
is `f_round ^ 0 = 1` and the bound reads `c_C / f_round`. -/
theorem forcedLaw_singleton_le_perForcedStay {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s
    : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) (σ : Laps.DecoratedSkeleton G) (m : ℕ)
    (hmin : σ.minimum ⟨C, hC⟩ = m)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, Condensation.ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    (hf : 0 < Laps.roundFactor G C P (Laps.largestSubtreeMass G P C))
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤
      ENNReal.ofReal (Laps.largestSubtreeMass G P C /
        Laps.roundFactor G C P (Laps.largestSubtreeMass G P C) *
          (Laps.roundFactor G C P (Laps.largestSubtreeMass G P C) ^
            (1 / (Laps.exitRuleCount G C : ℝ))) ^ m) := by
  exact Laps.DecoratedSkeleton.forcedLaw_singleton_le_perForcedStay_of_below hPp hPsub hC hmin
      hbelow
    hf τ hent

/-- **E-V-39(a)′, when a round is lossy** (V.39(a)′). `f_round < 1` exactly when every round
of `C` contains a lossy segment.

Reading: a round and `f_round` are as in `forcedLaw_singleton_le_rounds`; "a lossy segment" is
`Laps.Segment.IsLossy` (a production of conditional probability below one or a side reference), and
a round is lossy when one of its segments is (`Laps.SegmentChain.IsLossy`). Stated at EVERY mass
`0 ≤ c < 1` of a side reference, not only at `c_C` (`c_C` is such a mass at a proper, strictly
positive base and a cyclic `C`, `largestSubtreeMass_lt_one`), for every proper `P` and every `C`,
cyclic or not. When `C` has no round the round factor is the junk `0` and both sides hold. -/
theorem roundFactor_lt_one_iff {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (C : Finset V) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    Laps.roundFactor G C P c < 1 ↔ ∀ r : Laps.Round G C, r.IsLossy P := by
  exact Laps.roundFactor_lt_one_iff hPp hc0 hc1

/-- **E-V-39(a)′, the round factor against the forced-stay factor** (V.39(a)′).
`f_round ≤ min(1, f_C^{g_C})`.

Reading: `f_round` and `f_C` are `Laps.roundFactor` and `Laps.forcedStayFactor`, `g_C` is
`Laps.exitRuleCount G C`, the exit rules of `C`. Stated at every mass `0 ≤ c ≤ 1` of a side
reference, for every proper `P` and every `C`, as in `roundFactor_lt_one_iff`. -/
theorem roundFactor_le_min_forcedStayFactor_pow {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (C : Finset V) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Laps.roundFactor G C P c ≤ min 1 (Laps.forcedStayFactor G C P c ^ Laps.exitRuleCount G C) := by
  exact le_min (Laps.roundFactor_le_one hPp hc0 hc1)
    (Laps.roundFactor_le_forcedStayFactor_pow hPp hc0 hc1)

/-- **Witness skeleton of V.39(a)′** (local to this file): `A → a⟨B⟩ | b⟨B⟩ | x`, `B → c⟨A⟩ | y`
(rules `A = 0`, `B = 1`; productions numbered in the order written; terminals are not modelled). -/
abbrev roundFactorGrammar : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by split_ifs <;> omega⟩⟩
  mult R p S := if S ≠ R ∧ p.val + 1 < (if R = 0 then 3 else 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-39(a)′, witness: the per-round rate is finer** (V.39(a)′). On `A → a⟨B⟩ | b⟨B⟩ | x`,
`B → c⟨A⟩ | y` the forced-stay factor is one and the round factor is below one.

Reading: the skeleton is `roundFactorGrammar`, `C = {A, B}`, stated to be its one cyclic component;
the base is any proper, strictly positive law, a side reference has any mass `0 ≤ c < 1` (the
skeleton has none). `B` has one stay, whose segment is not lossy, so `f_C = 1`; a round is two
segments, one of which starts at `A` and chooses between two stays. -/
theorem witness_roundFactorGrammar_roundFactor_lt_one (P : roundFactorGrammar.ProdFun)
    (hPp : roundFactorGrammar.IsProperLaw P) (hPpos : roundFactorGrammar.IsPositiveLaw P)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Condensation.cycComponents roundFactorGrammar = {Finset.univ} ∧
      Laps.forcedStayFactor roundFactorGrammar Finset.univ P c = 1 ∧
      Laps.roundFactor roundFactorGrammar Finset.univ P c < 1 := by
  exact ⟨RoundFactorWitness.cycComponents_eq,
    RoundFactorWitness.forcedStayFactor_eq_one_and_roundFactor_lt_one P hPp hPpos c hc0 hc1⟩

open scoped NNReal in
/-- **E-V-39(a), (a)′, at every setting, with one constant** (V.39(a)). For every proper, strictly
positive, subcritical law and every cyclic component `C`, one number `c < 1` serves every setting
(every minimum and width of every component, either position of the switch): every derivation that
enters `C` has forced mass at most `c · f_C(c)^m` and at most `c · f_round(c)^⌊m/g_C⌋`, `m` the
minimum on `C` and the two factors read at `c`. -/
theorem exists_lt_one_forall_forcedLaw_singleton_le {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : Finset V) (hC : C ∈ Condensation.cycComponents G) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (σ : Laps.DecoratedSkeleton G) (τ : G.Derivation s),
      (∃ n : DerivationNodes.Node τ, n.rule ∈ C) →
        σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal
          (c * Laps.forcedStayFactor G C P c ^ σ.minimum ⟨C, hC⟩) ∧
        σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal
          (c * Laps.roundFactor G C P c ^ (σ.minimum ⟨C, hC⟩ / Laps.exitRuleCount G C)) := by
  exact Laps.DecoratedSkeleton.exists_lt_one_forall_forcedLaw_singleton_le hPp hPpos hPsub hC

open scoped NNReal in
open Laps.ForcedBelowWitness in
/-- **E-V-39(a), witness: a forced component below** (V.39(a)). On `S → s⟨S⟩ | t⟨A⟩`,
`A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` at `(1/2, 1/2)`, `(1/2, 1/2)`, `(1/10, 9/10)`, with `C = {S}` at
width one: when `{A, B}` is at minimum one (width one), or at width two (minimum `0`), at every
minimum `m` of `C` some derivation that enters `C` has forced mass above both bounds read at `c_C`.
-/
theorem witness_forcedBelow_exists_lt_forcedLaw (m : ℕ) {a W : ℕ} (hW : 0 < W)
    (haW : (a = 1 ∧ W = 1) ∨ (a = 0 ∧ W = 2)) :
    ∃ τ : grammar.Derivation 0, (∃ n : DerivationNodes.Node τ, n.rule ∈ compS.1) ∧
      ENNReal.ofReal (Laps.largestSubtreeMass grammar law compS.1 *
        Laps.roundFactor grammar compS.1 law (Laps.largestSubtreeMass grammar law compS.1) ^
          (m / Laps.exitRuleCount grammar compS.1)) <
          (setting m a W hW).forcedLaw law isProperLaw_law 0 {τ} ∧
      ENNReal.ofReal (Laps.largestSubtreeMass grammar law compS.1 *
        Laps.forcedStayFactor grammar compS.1 law (Laps.largestSubtreeMass grammar law compS.1) ^
          m) < (setting m a W hW).forcedLaw law isProperLaw_law 0 {τ} := by
  exact exists_lt_forcedLaw_setting m hW haW

/-- **E-V-39(b), no choice: `f_C = 1`** (V.39(b)). If every rule of `C` has exactly
one stay and that stay has one in-component child, the forced-stay factor is one.

Reading: "no choice" is the library `Laps.IsNoChoice G C`; `f_C` is `Laps.forcedStayFactor G C P c`,
stated at EVERY factor `c` of a side reference (the case `c = c_C` is an instance); the base is a
proper law and the grammar productive (a cyclic component of a productive grammar has an exit rule,
so a segment exists and the supremum is not the empty one). -/
theorem forcedStayFactor_eq_one_of_isNoChoice {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (hG : G.Productive) (P : G.ProdFun) (hPp : G.IsProperLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) (hnc : Laps.IsNoChoice G C) (c : ℝ) :
    Laps.forcedStayFactor G C P c = 1 := by
  exact Laps.forcedStayFactor_eq_one_of_isNoChoice hG hPp hC hnc c

/-- **E-V-39(b), one exit rule: the minimum alone moves no mass** (V.39(b)). On a
no-choice component whose cycle has ONE exit rule, the forced law at any `L_C` and `W_C = 1` gives
"`L_C` forced stays then the caller's exit" exactly the mass the caller's shortest derivation
through `C` with that exit had.

Reading: "no choice" is `Laps.IsNoChoice G C`, one exit rule is `Laps.exitRuleCount G C
= 1`; an entry into `C` at `R ∈ C` draws from the forced law from `R` (context-freeness, as
`forcedLaw_exitRulePassCount_le`); the setting has `σ.minimum C = L`, `σ.width ≡ 1`, minimum `0` on
every other cyclic component, switch off; "`L_C` forced stays then the caller's exit `e`" is the
library event `Laps.exitRulePassCountExitEvent G C R L T e` (`L` stays at the exit rules of `C` —
`Laps.exitRulePassCount` — and the exit `e` applied at `T ∈ C`); "the caller's shortest derivation
through `C` with that exit" is the caller's event at no stay at an exit rule,
`exitRulePassCountExitEvent G C R 0 T e`, under `P`'s derivation law from `R`; the masses are of
events (the sum over the subtrees outside `C` hanging from the passes, each of total mass one). An
`e` that is not an exit of a rule of `C` makes both sides `0`. -/
theorem forcedLaw_exitRulePassCountExitEvent_eq {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G) (hnc : Laps.IsNoChoice G C)
    (hg : Laps.exitRuleCount G C = 1) (σ : Laps.DecoratedSkeleton G) (L : ℕ)
    (hmin : σ.minimum ⟨C, hC⟩ = L) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) (R : V) (hR : R ∈ C) (T : V) (e : G.Production T)
        :
    σ.forcedLaw P hPp R (Laps.exitRulePassCountExitEvent G C R L T e) =
      G.derivationMeasure P hPp R (Laps.exitRulePassCountExitEvent G C R 0 T e) := by
  exact Laps.forcedLaw_exitRulePassCountExitEvent_eq hPp hPsub hC hnc hg σ hmin hwid hother hR T e

/-- **E-V-39(b)′, no choice: one inside path per forced-stay count and exit** (V.39(b)′).
In a no-choice cyclic component `C`, two derivations from a rule `R ∈ C` that make the same number
of stays at the exit rules of `C` and leave `C` by the same exit have the same part inside `C`.

Reading: "no choice" (every rule of `C` has exactly one stay, with one in-component child) is the
library `Laps.IsNoChoice G C`; the forced-stay count is the count of stays at exit rules
`Laps.exitRulePassCount G C`; "leaves `C` by the exit `e` at `T`" is
`Laps.ExitsVia G C τ T e`; the part of a derivation inside `C` is the library
`Laps.inComponentPath C τ` (the (rule, production) pairs from the root along in-component children
up to the exit). "One derivation per forced-stay count and exit" is read as: the inside path is the
invariant fixed by the count and the exit (this statement), and every count, with every exit of the
exit rule it reaches, is realised (`exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia`).
Whole derivations are NOT determined: they differ freely in the subtrees below children outside `C`,
which never return to `C`. Stated for every grammar (no productivity is read: the uniqueness needs
none). -/
theorem inComponentPath_eq_of_exitRulePassCount_eq {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton
    V)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G) (hnc : Laps.IsNoChoice G C)
    {R : V} (hR : R ∈ C) {T : V} {e : G.Production T} (τ₁ τ₂ : G.Derivation R)
    (hn : Laps.exitRulePassCount G C τ₁ = Laps.exitRulePassCount G C τ₂)
    (h₁ : Laps.ExitsVia G C τ₁ T e) (h₂ : Laps.ExitsVia G C τ₂ T e) :
    Laps.inComponentPath C τ₁ = Laps.inComponentPath C τ₂ := by
  exact Laps.inComponentPath_eq_of_exitRulePassCount_eq hC hnc τ₁ τ₂ hR hn h₁ h₂

/-- **E-V-39(b)′, no choice: every forced-stay count and exit is realised** (V.39(b)′).
On a productive grammar, for a no-choice cyclic component `C`, every rule `R ∈ C` and every count
`L`, the inside path after `L` stays at exit rules reaches one exit rule `T` of `C`, and every exit
of `T` is realised: for each exit `e` of `T` some derivation from `R` makes exactly `L` stays at the
exit rules of `C` and leaves `C` by `e` at `T`.

Reading: the objects are those of `inComponentPath_eq_of_exitRulePassCount_eq` (`Laps.IsNoChoice`,
`Laps.exitRulePassCount`, `Laps.ExitsVia`), with `Laps.IsCyclicExitRule` (a rule of a
cyclic component with an exit) and `Condensation.IsExit` (a production that is not the stay). This
is the existence half of "one derivation per forced-stay count and exit": with
`inComponentPath_eq_of_exitRulePassCount_eq`, the pair (count `L`, exit `e` of the exit rule `T`
reached after `L` passes) indexes the inside paths from `R` exactly. The exit rule `T` is determined
by `R` and `L` (the walk inside `C` is forced between stays at exit rules); the statement names it
existentially. Productivity (every rule of `G` derives a finished derivation) supplies the subtrees
outside `C`. -/
theorem exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia {V : Type} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hnc : Laps.IsNoChoice G C) (L : ℕ) {R : V} (hR : R ∈ C) :
    ∃ T, T ∈ C ∧ Laps.IsCyclicExitRule G T ∧ ∀ e : G.Production T, Condensation.IsExit G T e →
      ∃ τ : G.Derivation R, Laps.exitRulePassCount G C τ = L ∧
        Laps.ExitsVia G C τ T e := by
  exact Laps.exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia hG hC hnc L hR

/-- **E-V-39(b), witness: the minimum can concentrate mass** (V.39(b)). With several
exit rules the exit row met after `m` forced stays depends on `m`, and the minimum can CONCENTRATE
mass: on `A → a⟨B⟩ (½) | x (½)`, `B → b⟨A⟩ (0.1) | y (0.9)`, at `L = 1` the derivation `a B y` has
mass `0.9` against the base's heaviest `0.5`.

Reading: the skeleton is `coarsestMergeStartGrammar` (`A = 0`, `B = 1`), its one cyclic component
`{A, B}` with both rules exit rules; the base is a proper law with `P(a⟨B⟩ | A) = ½`, `P(b⟨A⟩ | B) =
0.1`; the setting is `L = 1`, `W = 1`, switch off; "the derivation `a B y` has mass `0.9`" is read
as: some derivation from `A` has forced mass `0.9`, and every derivation's base mass is at most
`0.5`. -/
theorem witness_coarsestMergeStartGrammar_concentration (P : coarsestMergeStartGrammar.ProdFun) (hPp
    : coarsestMergeStartGrammar.IsProperLaw P)
    (hA : P 0 0 = 1 / 2) (hB : P 1 0 = 1 / 10) :
    Condensation.cycComponents coarsestMergeStartGrammar = {Finset.univ} ∧
    (∀ R, Laps.IsCyclicExitRule coarsestMergeStartGrammar R) ∧
    (∃ τ : coarsestMergeStartGrammar.Derivation 0,
      (⟨fun _ => 1, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton coarsestMergeStartGrammar).forcedLaw P hPp 0 {τ} = ENNReal.ofReal
              (9 / 10)) ∧
    ∀ τ : coarsestMergeStartGrammar.Derivation 0,
      coarsestMergeStartGrammar.derivationMeasure P hPp 0 {τ} ≤ ENNReal.ofReal (1 / 2) := by
  exact Laps.TwoExitRuleWitness.concentration_witness P hPp hA hB

/-- **E-V-39(b), no choice: when the heaviest mass keeps a floor** (V.39(b)). On a no-choice
component `C`, some derivation from each rule of `C` keeps a mass at least a fixed `κ > 0` at every
minimum exactly when every rule outside `C` that a stay of `C` references has a derivation of
probability one; so it does when no stay references a rule outside `C`.

Reading: "no choice" is `Laps.IsNoChoice G C`; the setting is `L_C = m`, minimum `0` on every other
cyclic component, width one, switch off, and an entry into `C` at `R` draws from the forced law from
`R` (context-freeness); "a derivation of probability one" is `d.prob P = 1`; `P` is proper and
subcritical, zero probabilities allowed. -/
theorem exists_pos_forall_exists_le_forcedLaw_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G) (hnc : Laps.IsNoChoice G C) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ, ∀ R ∈ C, ∃ τ : G.Derivation R,
      ENNReal.ofReal κ ≤ (Laps.DecoratedSkeleton.minimumOn G C m).forcedLaw P hPp R {τ}) ↔
    ∀ S ∈ C, ∀ q : G.Production S, Condensation.IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1 := by
  exact Laps.DecoratedSkeleton.exists_pos_forall_exists_le_forcedLaw_minimumOn_iff hPp hPsub hC hnc

/-- **E-V-39(b), no choice: the heaviest mass keeps a floor on the rigid components** (V.39(b), with
II.D9). At a strictly positive law, some derivation from each rule of a no-choice component `C`
keeps a mass at least a fixed `κ > 0` at every minimum exactly when `C` is rigid.

Reading: as `exists_pos_forall_exists_le_forcedLaw_iff`; "rigid" is `Condensation.IsRigid G C`: `C`
is a cyclic component, linear, with one stay per rule, and every rule outside `C` that a stay
references has one derivation only. -/
theorem exists_pos_forall_exists_le_forcedLaw_iff_isRigid {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hnc : Laps.IsNoChoice G C) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ, ∀ R ∈ C, ∃ τ : G.Derivation R,
      ENNReal.ofReal κ ≤ (Laps.DecoratedSkeleton.minimumOn G C m).forcedLaw P hPp R {τ}) ↔
    Condensation.IsRigid G C := by
  exact Laps.DecoratedSkeleton.exists_pos_forall_exists_le_forcedLaw_minimumOn_iff_isRigid hPp hPpos
    hPsub hC hnc

/-- **E-V-39(b), no choice: the floor at every width and from every start** (V.39(b)). On a
no-choice component `C`, reachable from the start, every rule outside `C` that a stay of `C`
references having a derivation of probability one (so `C` is rigid), for every width `W_C` some
`κ > 0` is such that at every minimum `L_C`, the other components unforced and either position of
the switch, some derivation that enters `C` has forced mass at least `κ`.

Reading: `P` is proper, strictly positive and subcritical; "the other components unforced" is
minimum `0` and width one; "enters `C`" is: some node carries a rule of `C`; the hypothesis on the
stays is that of `exists_pos_forall_exists_le_forcedLaw_iff`, which at a strictly positive law is
that `C` is rigid (`exists_pos_forall_exists_le_forcedLaw_iff_isRigid`). -/
theorem exists_pos_forall_exists_enters_le_forcedLaw {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : Finset V) (hC : C ∈ Condensation.cycComponents G) (hnc : Laps.IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, Condensation.IsStay G S q → ∀ U ∉ C,
      G.mult S q U ≠ 0 → ∃ d : G.Derivation U, d.prob P = 1)
    (s R : V) (hR : R ∈ C) (hsR : Relation.ReflTransGen (Condensation.Refs G) s R) (W : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : Laps.DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∃ τ : G.Derivation s, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
        ENNReal.ofReal κ ≤ σ.forcedLaw P hPp s {τ} := by
  exact Laps.DecoratedSkeleton.exists_pos_forall_exists_enters_le_forcedLaw_singleton hPp hPpos
    hPsub hC hnc hside hsR hR W

/-- **E-V-39(b), no choice: a reference outside `C` makes the heaviest mass fall** (V.39(b)). On a
no-choice component `C`, if a stay references a rule outside `C` with no derivation of probability
one, the heaviest mass falls geometrically in the minimum: some `c < 1` and `n ≥ 1` bound the forced
mass of every derivation entering `C` by `c^⌊L_C/n⌋`, at every width of `C`, every start and either
position of the switch, nothing reachable from `C` being forced.

Reading: "entering `C`" is: some node carries a rule of `C`; `c` and `n` depend on the grammar, `C`
and `P` alone; `⌊L_C/n⌋` is division in `ℕ`. -/
theorem exists_lt_one_forall_forcedLaw_le_pow_of_isNoChoice {V : Type} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hnc : Laps.IsNoChoice G C) (B U : V) (hB : B ∈ C) (q : G.Production B)
    (hq : Condensation.IsStay G B q) (hU : U ∉ C) (hBU : G.mult B q U ≠ 0)
    (hd : ∀ d : G.Derivation U, d.prob P ≠ 1) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ c < 1 ∧ 0 < n ∧ ∀ σ : Laps.DecoratedSkeleton G,
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
        (∃ S ∈ C, ∃ T ∈ D.1, Condensation.ReachByStep G S T) →
          σ.minimum D = 0 ∧ σ.width D = 1) →
      ∀ (s : V) (τ : G.Derivation s), (∃ ν : DerivationNodes.Node τ, ν.rule ∈ C) →
        σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (c ^ (σ.minimum ⟨C, hC⟩ / n)) := by
  exact Laps.DecoratedSkeleton.exists_lt_one_forall_forcedLaw_singleton_le_pow_of_isNoChoice hPp
    hPsub hC hnc hB hq hU hBU hd

/-- **Witness skeleton of V.39(b), no choice** (local to this file): rules `A = 0`, `D = 1`;
`A → ⟨A⟩⟨D⟩ | a`, `D → d₁ | d₂` (productions `0`, `1` in the order written). -/
abbrev noChoiceFallGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p _ := if R = 0 ∧ p.val = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-39(b), witness: no choice does not keep the heaviest mass** (V.39(b)). On
`A → ⟨A⟩⟨D⟩ | a`, `D → d₁ | d₂` at `(½, ½)`, nothing is chosen in the component `{A}` and its
forced-stay factor is one, yet at every minimum `L` no derivation from `A` has forced mass above
`2^{−L}`.

Reading: the skeleton is `noChoiceFallGrammar`; `P` is any proper law with `P(⟨A⟩⟨D⟩ | A) < 1` and
both productions of `D` at `½`; `f_C` is `Laps.forcedStayFactor` at every price `c` of a side
reference; the setting is arbitrary (any width, either position of the switch), `L` its minimum on
the one cyclic component. -/
theorem witness_noChoiceFallGrammar_forcedLaw_le (P : noChoiceFallGrammar.ProdFun)
    (hPp : noChoiceFallGrammar.IsProperLaw P) (hA : P 0 0 < 1)
    (hD : ∀ p : noChoiceFallGrammar.Production 1, P 1 p = 1 / 2) :
    Condensation.cycComponents noChoiceFallGrammar = {{0}} ∧
    Laps.IsNoChoice noChoiceFallGrammar {0} ∧
    (∀ c, Laps.forcedStayFactor noChoiceFallGrammar {0} P c = 1) ∧
    ∀ (hC : {0} ∈ Condensation.cycComponents noChoiceFallGrammar)
      (σ : Laps.DecoratedSkeleton noChoiceFallGrammar) (τ : noChoiceFallGrammar.Derivation 0),
      σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal ((1 / 2) ^ σ.minimum ⟨{0}, hC⟩) := by
  exact (Laps.NoChoiceFallWitness.falling_mass_witness (P := P) hPp hA hD).imp_right fun h =>
    h.imp_right fun h => h.imp_right fun h _ => h

/-- **E-V-39(b), witness: a minimum elsewhere does not move the heaviest mass** (V.39(b)). On
`s → a | ⟨A⟩`, `A → ⟨A⟩ | b`, at every minimum and width on `{A}`, the switch off, the derivation
`a` keeps its base mass `P(a | s)`; and when `a` is the likelier production of `s` it is the
heaviest derivation of the base and of every one of these forced laws.

Reading: the skeleton is `selfLoopTailGrammar` (`s = 0`, `A = 1`; production `0` of `s` is `a`); the
derivation `a` is given as the one derivation of size one. With the switch on `a` has mass zero at
every strictly positive law (`Laps.HeaviestUnmovedWitness` in the library). -/
theorem witness_selfLoopTailGrammar_forcedLaw_heaviest (P : selfLoopTailGrammar.ProdFun)
    (hPp : selfLoopTailGrammar.IsProperLaw P) (hPsub : selfLoopTailGrammar.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton selfLoopTailGrammar) (hsw : σ.switch = false) :
    ∃ τ₀ : selfLoopTailGrammar.Derivation 0, DerivationLaw.nodeCount τ₀ = 1 ∧
      σ.forcedLaw P hPp 0 {τ₀} = ENNReal.ofReal (P 0 0) ∧
      selfLoopTailGrammar.derivationMeasure P hPp 0 {τ₀} = ENNReal.ofReal (P 0 0) ∧
      (P 0 1 ≤ P 0 0 → ∀ τ : selfLoopTailGrammar.Derivation 0,
        σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal (P 0 0) ∧
        selfLoopTailGrammar.derivationMeasure P hPp 0 {τ} ≤ ENNReal.ofReal (P 0 0)) := by
  exact ⟨SelfLoopTailWitness.tailDeriv 0, SelfLoopTailWitness.nodeCount_tailDeriv 0,
    Laps.HeaviestUnmovedWitness.unmoved_mass_witness hPp hPsub σ hsw⟩

/-- **E-V-39(b), witness: the minimum can spread mass** (V.39(b)). On `A → a⟨B⟩ (0.1) | x (0.9)`,
`B → b⟨A⟩ (½) | y (½)` the heaviest derivation from `A` has mass `0.9` under the base and `0.5` at
`L = 1`: the same grammar as `witness_coarsestMergeStartGrammar_concentration`, at another law.

Reading: the skeleton is `coarsestMergeStartGrammar` (`A = 0`, `B = 1`); the setting is `L = 1`,
`W = 1`, switch off; "the heaviest derivation has mass `x`" is: some derivation has mass `x` and
none has more. -/
theorem witness_coarsestMergeStartGrammar_spreading (P : coarsestMergeStartGrammar.ProdFun)
    (hPp : coarsestMergeStartGrammar.IsProperLaw P)
    (hA : P 0 0 = 1 / 10) (hB : P 1 0 = 1 / 2) :
    ((∃ τ : coarsestMergeStartGrammar.Derivation 0,
        coarsestMergeStartGrammar.derivationMeasure P hPp 0 {τ} = ENNReal.ofReal (9 / 10)) ∧
      ∀ τ : coarsestMergeStartGrammar.Derivation 0,
        coarsestMergeStartGrammar.derivationMeasure P hPp 0 {τ} ≤ ENNReal.ofReal (9 / 10)) ∧
    (∃ τ : coarsestMergeStartGrammar.Derivation 0,
      (⟨fun _ => 1, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
        Laps.DecoratedSkeleton coarsestMergeStartGrammar).forcedLaw P hPp 0 {τ} =
          ENNReal.ofReal (1 / 2)) ∧
    ∀ τ : coarsestMergeStartGrammar.Derivation 0,
      (⟨fun _ => 1, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
        Laps.DecoratedSkeleton coarsestMergeStartGrammar).forcedLaw P hPp 0 {τ} ≤
          ENNReal.ofReal (1 / 2) := by
  exact (Laps.TwoExitRuleWitness.spreading_witness (P := P) hPp hA hB).imp_right fun h =>
    h _ (fun _ => rfl) (fun _ => rfl)

/-- **E-V-39(c), the width** (V.39(c)). On a no-choice component (every rule of `C` has
exactly one stay and that stay has one in-component child), the entry's forced-stay count under the
forced law (the drawn minimum plus the caller's overrun) has no atom above `g_C / W_C`, `g_C` the
number of exit rules on `C`'s cycle; so two independent entries have the same count with probability
at most `g_C / W_C`, and a stage of `n_j` draws through the component has at most
`n_j (n_j − 1) g_C / (2 W_C)` expected colliding pairs from it (the birthday rule against the
stage's batch).

Reading: an entry into `C` at the rule `R ∈ C` draws from the forced law from `R`
(context-freeness); its forced-stay count is `exitRulePassCount G C` (the exit-rule nodes of `C`
applying a stay); `g_C` is `exitRuleCount G C`; `W_C` is `σ.width` at `C`; the same-count
probability is the collision probability `Σ_k Pr(count = k)²` of the count's law (the expected
colliding pairs of a stage are `C(n_j, 2)` times it). The ranges of the other components are free
(the count reads only the nodes of `C`). -/
theorem forcedLaw_exitRulePassCount_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (C : Finset V)
    (hC : C ∈ Condensation.cycComponents G)
    (hstay : ∀ R ∈ C, ∃! p : G.Production R, Condensation.IsStay G R p)
    (hone : ∀ R ∈ C, ∀ p : G.Production R, Condensation.IsStay G R p → ∑ S ∈ C, G.mult R p S = 1)
    (σ : Laps.DecoratedSkeleton G) (R : V) (hR : R ∈ C) :
    (∀ k : ℕ, σ.forcedLaw P hPp R ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) ≤
      (exitRuleCount G C : ℝ≥0∞) / (σ.width ⟨C, hC⟩ : ℝ≥0∞)) ∧
    ∑' k : ℕ, σ.forcedLaw P hPp R ((fun τ : G.Derivation R => exitRulePassCount G C τ) ⁻¹' {k}) ^ 2
      ≤ (exitRuleCount G C : ℝ≥0∞) / (σ.width ⟨C, hC⟩ : ℝ≥0∞) := by
  exact Laps.forcedLaw_exitRulePassCount_le hPp hPsub hC
    (fun R hR => ⟨hstay R hR, hone R hR⟩) σ hR

/-- **E-V-39(c), witness: `g_C` is needed** (V.39(c)). On `A → a⟨B⟩ (p) | x`,
`B → b⟨A⟩ (q) | y` (two exit rules), at `W = 3`, the collision of the entry's forced-stay count
tends to `5/9 > 1/3 = 1/W` as `p → 0`, `q → 1`. (With `B → b⟨A⟩` alone, `g_C = 1` and the bound is
`1/W`: `forcedLaw_exitRulePassCount_le` at that grammar, not restated.)

Reading: the skeleton is `coarsestMergeStartGrammar`; the entry is the start `A = 0`; the setting is
`L = 0`, `W = 3`, switch off; `p → 0`, `q → 1` is read along every sequence of proper strictly
positive bases with `P_n(a⟨B⟩ | A) → 0` and `P_n(b⟨A⟩ | B) → 1`; the collision is as in
`forcedLaw_exitRulePassCount_le`. -/
theorem witness_coarsestMergeStartGrammar_collision_tendsto (P : ℕ
    → coarsestMergeStartGrammar.ProdFun) (hPp : ∀ n, coarsestMergeStartGrammar.IsProperLaw (P n))
    (hPpos : ∀ n, coarsestMergeStartGrammar.IsPositiveLaw (P n))
    (hp : Tendsto (fun n => P n 0 0) atTop (𝓝 0)) (hq : Tendsto (fun n => P n 1 0) atTop (𝓝 1)) :
    exitRuleCount coarsestMergeStartGrammar Finset.univ = 2 ∧
    Tendsto (fun n => ∑' k : ℕ,
      (⟨fun _ => 0, fun _ => 3, fun _ => Nat.succ_pos 2, false⟩ :
          Laps.DecoratedSkeleton coarsestMergeStartGrammar).forcedLaw (P n) (hPp n) 0
        ((fun τ : coarsestMergeStartGrammar.Derivation 0 => exitRulePassCount
            coarsestMergeStartGrammar
            Finset.univ τ) ⁻¹'
          {k}) ^ 2) atTop (𝓝 (5 / 9)) := by
  exact Laps.TwoExitRuleWitness.collision_witness P hPp hPpos hp hq

/-! #### V.40, V.41 — attainability; the search's certificate -/

/-- **E-V-40, attainability** (V.40). With a cyclic component reachable from `s`, at a
stage ending at `N > N_j` every earlier stage of which met the budget (`N_j ℛ(N_j) ≤ δ N_j`), for
every `δ > 0` there is a setting with `ℛ(N; P^{L,W,sw}) ≤ δ`.

Reading: the history is any family `F` of probability laws (the earlier stage laws among them) of
`N_j = F.drawCount` draws; the cumulative head is any finite head `H₀`, and the history's budget is
read at it, `headExactTotal H₀ F ≤ δ N_j` (implied by the same budget read at an earlier head
contained in `H₀`, by `headExactTotal_antitone`); the stage has `m ≥ 1` draws and ends at
`N = N_j + m`; the candidate is read at `H₀` united with its own heavy head at `1/N`, as
`Ramp.stageReadHead` does. -/
theorem exists_setting_headExactReading_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    [DecidableEq (G.Derivation s)] {κ : Type*}
    (F : Occupancy.DrawFamily (G.Derivation s) κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (H₀ : Finset (G.Derivation s))
    (δ : ℝ) (hδ : 0 < δ) (hhist : Ramp.headExactTotal H₀ F.lawProfile ≤ δ * F.drawCount)
    (m : ℕ) (hm : 0 < m) :
    ∃ σ : Laps.DecoratedSkeleton G,
      Ramp.headExactReading
          (H₀ ∪ Ramp.heavyHeadFinset (σ.forcedLaw P hPp s)
            ((F.drawCount + m : ℕ) : ℝ≥0∞)⁻¹)
          F (σ.forcedLaw P hPp s) m ≤ δ := by
  exact Laps.exists_setting_headExactReading_le G s P hPp hPpos hPsub hcyc F hF H₀ δ hδ
    hhist m hm

/-- **E-V-41, met is certified** (V.41). A setting that the search returns with `met = true` meets
the budget at the head-exact measure, hence at the exact measure (V.38).

Reading: one stage's search (`StageSearch.SearchInput.search` in the budgeted mode, any node cap and
step cap, from any start) over the settings of `G`, whose certifying reading is a certified upper
end of the head-exact reading of each setting's forced law, at a head `Hd σ` of the setting's own
(any finite heads: `stageReadHead` among them), against a history `F` of probability laws, at a
stage of `m ≥ 1` draws. The candidate steps, the steering reading, its fixed part and the costs are
any (the certificate reads none of them); a stage of the recursion `StageSearch.stageOutcome` is
such a search. -/
theorem search_met_headExactReading_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) {κ : Type*}
    (F : Occupancy.DrawFamily (G.Derivation s) κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (hm : 0 < m)
    (Hd : Laps.DecoratedSkeleton G → Finset (G.Derivation s))
    (I : StageSearch.SearchInput (Laps.DecoratedSkeleton G))
    (hI : ∀ σ, Ramp.headExactReading (Hd σ) F (σ.forcedLaw P hPp s) m ≤ I.read σ)
    (δ : ℝ) (k : Option ℝ) (stepCap : ℕ) (σ₀ : Laps.DecoratedSkeleton G)
    (hmet : (I.search (.budgeted δ k) stepCap σ₀).met = some true) :
    Ramp.headExactReading (Hd (I.search (.budgeted δ k) stepCap σ₀).installed) F
        ((I.search (.budgeted δ k) stepCap σ₀).installed.forcedLaw P hPp s) m ≤ δ ∧
    (F.extend ((I.search (.budgeted δ k) stepCap σ₀).installed.forcedLaw P hPp s)
      m).repeatFraction ≤ δ := by
  exact ⟨le_trans (hI _) (I.read_installed_search_le hmet),
    (Ramp.reading_exactMeasure F _ (Nat.add_pos_left hm _).ne').symm.trans_le
      (le_trans (@Ramp.reading_exactMeasure_le_headExactReading _ _ _ _ _ _ hF (Hd _) _
        (Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw hPp s
          (Laps.DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub)) m)
        (le_trans (hI _) (I.read_installed_search_le hmet)))⟩
/-- **E-V-41, the hold** (V.41). A hold fixes the setting of least certified upper end among those
the stage read and reports `met = false`; the forced law of the held setting is a proper law (V.37).

Reading: as `search_met_headExactReading_le`, in any mode; "a hold" is an outcome without
`met = some true` (a hold of the budgeted mode, or any outcome of the cost mode); the installed
setting is among the settings read and its certifying reading is at most every one of theirs; its
forced law is a probability law. The third conjunct gives the report: `some false` in the budgeted
mode, `none` in the cost mode, which has no budget to meet. -/
theorem search_read_installed_le_of_met_ne {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (I : StageSearch.SearchInput (Laps.DecoratedSkeleton G)) (mode : StageSearch.SearchMode)
    (stepCap : ℕ) (σ₀ : Laps.DecoratedSkeleton G)
    (hmet : (I.search mode stepCap σ₀).met ≠ some true) :
    (∀ t ∈ (I.search mode stepCap σ₀).readList,
      I.read (I.search mode stepCap σ₀).installed ≤ I.read t) ∧
    (I.search mode stepCap σ₀).installed ∈ (I.search mode stepCap σ₀).readList ∧
    (I.search mode stepCap σ₀).met = mode.budget.map (fun _ => false) ∧
    IsProbabilityMeasure ((I.search mode stepCap σ₀).installed.forcedLaw P hPp s) := by
  exact ⟨I.read_installed_le_of_met_ne mode stepCap [] σ₀ hmet,
    I.installed_mem_readList mode stepCap [] σ₀, I.met_search_eq_map_of_ne mode stepCap σ₀ hmet,
    Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw hPp s
      (Laps.DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub)⟩
/-- **E-V-41, the cost mode's report** (V.41). In the cost mode the reported reading
is a certified upper end of the installed law's repeat fraction.

Reading: as `search_met_headExactReading_le`, in the cost mode `StageSearch.SearchMode.cost k`; the
reported reading is the certifying reading of the installed setting; the repeat fraction is the
exact measure's reading, the expected repeat fraction of `F` extended by the installed law. -/
theorem search_cost_repeatFraction_le_read {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) {κ : Type*}
    (F : Occupancy.DrawFamily (G.Derivation s) κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (hm : 0 < m)
    (Hd : Laps.DecoratedSkeleton G → Finset (G.Derivation s))
    (I : StageSearch.SearchInput (Laps.DecoratedSkeleton G))
    (hI : ∀ σ, Ramp.headExactReading (Hd σ) F (σ.forcedLaw P hPp s) m ≤ I.read σ)
    (k : ℝ) (stepCap : ℕ) (σ₀ : Laps.DecoratedSkeleton G) :
    (F.extend ((I.search (.cost k) stepCap σ₀).installed.forcedLaw P hPp s) m).repeatFraction ≤
      I.read (I.search (.cost k) stepCap σ₀).installed := by
  exact (Ramp.reading_exactMeasure F _ (Nat.add_pos_left hm _).ne').symm.trans_le
    (le_trans (@Ramp.reading_exactMeasure_le_headExactReading _ _ _ _ _ _ hF (Hd _) _
      (Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw hPp s
        (Laps.DecoratedSkeleton.isSubcriticalLaw_rows hPp hPsub)) m) (hI _))
/-- **E-V-41, the rounds** (V.41). The search's cost is at most the step cap many rounds per stage:
it reads at most `stepCap + 1` settings. (The cost of a round — a solve of V.D22's systems per
candidate and one head walk — is not stated.)

Reading: any search data over the settings of `G`, any mode. -/
theorem length_readList_search_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (I : StageSearch.SearchInput (Laps.DecoratedSkeleton G)) (mode : StageSearch.SearchMode)
    (stepCap : ℕ) (σ₀ : Laps.DecoratedSkeleton G) :
    (I.search mode stepCap σ₀).readList.length ≤ stepCap + 1 := by
  exact I.length_readList_search_le mode stepCap σ₀

/-! #### V.42–V.44 — the acyclic grammar; discovery; statelessness -/

/-- **E-V-42, the acyclic grammar at Diversity** (V.42). On a productive skeleton, when no cyclic
component is reachable from `s`, `Der(s)` is finite and the Diversity law is uniform on it
(IV.10(a)); among all laws on a finite set the uniform law has the least collision probability,
hence the least collision measure at every count; no i.i.d. stage law repeats less at that base.

Reading: "no cyclic component reachable" is `Condensation.IsAcyclicBelow G s`; the Diversity law is
the derivation law of `G.diversityBase.rows`, read through its point masses `τ.prob`; the
collision probability of a law `Q` is `Σ_τ Q(τ)²` (the collision measure of `N` i.i.d. draws is
`C(N, 2)/N` times it); "repeats less" is read at the exact measure: the expected number of
distinct derivations among `n` i.i.d. draws, `Σ_τ [1 − (1 − Q(τ))^n]`, is largest at the uniform
law. (ENUMERATE, II.D24, is not an i.i.d. law.) -/
theorem diversity_acyclicBelow_leastCollision {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V) (s : V)
    (hG : G.Productive) (hacyc : Condensation.IsAcyclicBelow G s) :
    Finite (G.Derivation s) ∧
    (∀ τ : G.Derivation s,
      τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation s)) ∧
    (∀ Q : ProbabilityMeasure (G.Derivation s),
      ∑' τ : G.Derivation s, τ.prob G.diversityBase.rows ^ 2 ≤
        ∑' τ : G.Derivation s, ((Q : Measure (G.Derivation s)) {τ}).toReal ^ 2) ∧
    ∀ (Q : ProbabilityMeasure (G.Derivation s)) (n : ℕ),
      ∑' τ : G.Derivation s, (1 - (1 - ((Q : Measure (G.Derivation s)) {τ}).toReal) ^ n) ≤
        ∑' τ : G.Derivation s, (1 - (1 - τ.prob G.diversityBase.rows) ^ n) := by
  exact Skeleton.diversity_acyclicBelow_leastCollision G hG s hacyc

/-- **E-V-43(a), discovery at Laps** (V.43(a)). With a cyclic component
reachable from `s`, Laps discovers at least a `1 − δ` fraction of its count at every
checkpoint it meets (the budget, as V.20(a)'s first clause) and, when every stage meets it,
`ln U(N)/ln N → 1` almost surely.

Reading: the stage laws `law j` are any probability laws on `Der(s)`, the forced laws of the
settings of `G` among them; the run is `StageClock.sweepMeasure N law` on a clock with slack; "stage
`j` meets the budget" is read at the exact measure of the run through `N_{j+1}`,
`repeatFraction ≤ δ` (a met stage certifies it, `search_met_headExactReading_le`); `U` is
`ProbabilityTheory.Occupancy.distinctCountUpto`; of `δ` only `δ < 1` is assumed.

Widened: that a cyclic component is reachable from `s` is not assumed. -/
theorem ae_tendsto_log_distinctCountUpto_of_budget {V : Type} [Fintype V] (G : Skeleton V) (s : V)
    (N : ℕ → ℕ) (σc : ℝ)
    (hN : StageClock.IsSlackCheckpoints N σc) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (δ : ℝ) (hδ1 : δ < 1) :
    (∀ j : ℕ, (StageClock.runDrawFamily N law (N (j + 1))).repeatFraction ≤ δ →
      (1 - δ) * N (j + 1) ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂StageClock.sweepMeasure N
            law)
      ∧
    ((∀ j : ℕ, (StageClock.runDrawFamily N law (N (j + 1))).repeatFraction ≤ δ) →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω)
            / Real.log n)
          atTop (𝓝 1)) := by
  exact ⟨fun j h => StageClock.mul_le_integral_distinctCountUpto N law (hN.one_le _) h,
    fun h => StageClock.ae_tendsto_log_distinctCountUpto_of_floor hN law (sub_pos.2 hδ1)
      fun j => StageClock.mul_le_integral_distinctCountUpto N law (hN.one_le _) (h j)⟩

/-- **E-V-43‴(b), the expected discovery at every count** (V.43(b)). At every count
`N` of a stage that follows a stage that met the budget, `𝔼 U(N) ≥ (1 − δ)(N − σ)/e`, `σ` the
checkpoint slack (V.D9).

Reading: binders as `ae_tendsto_log_distinctCountUpto_of_budget` (any stage laws on `Der(s)` run on
a clock with slack `σc`, the lap sweep's forced laws among them); "stage `j` meets the budget" is
`repeatFraction ≤ δ` of the run through `N_{j+1}`, as `ae_tendsto_log_distinctCountUpto_of_budget`.
A count of stage `j + 1` is an `n` with `N_{j+1} ≤ n ≤ N_{j+2}` (both ends admitted); of the stages
before it only stage `j` is assumed to meet the budget. Stage `0` is not covered: no stage comes
before it, so nothing would be assumed of its law. The theorem is about the counts `n ≥ N_1`. -/
theorem div_exp_le_integral_distinctCountUpto {V : Type} [Fintype V] (G : Skeleton V) (s : V) (N : ℕ
    → ℕ)
    (σc : ℝ) (hN : StageClock.IsSlackCheckpoints N σc)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (δ : ℝ) (hδ1 : δ < 1) :
    ∀ j n : ℕ, N (j + 1) ≤ n → n ≤ N (j + 2) →
      (StageClock.runDrawFamily N law (N (j + 1))).repeatFraction ≤ δ →
      (1 - δ) * ((n : ℝ) - σc) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N law := by
  exact fun j n hjn hnj h =>
    StageClock.mul_sub_div_le_integral_distinctCountUpto_of_le hN law (sub_nonneg.2 hδ1.le)
      (StageClock.mul_le_integral_distinctCountUpto N law (hN.one_le _) h) hjn hnj

/-- **E-V-43‴(b), the almost-sure discovery rate** (V.43(b)). When every stage meets
the budget, `liminf U(N)/N ≥ (1 − δ)/e` almost surely.

Reading: binders and "meets" as `ae_tendsto_log_distinctCountUpto_of_budget`; the liminf is of the
real sequence `U(n)/n` (bounded in `[0, 1]`, so the liminf carries no junk value). -/
theorem ae_le_liminf_distinctCountUpto_div_of_budget {V : Type} [Fintype V] (G : Skeleton V) (s : V)
    (N : ℕ → ℕ)
    (σc : ℝ) (hN : StageClock.IsSlackCheckpoints N σc)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (δ : ℝ) (hδ1 : δ < 1) :
    (∀ j : ℕ, (StageClock.runDrawFamily N law (N (j + 1))).repeatFraction ≤ δ) →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law, (1 - δ) / Real.exp 1 ≤
        liminf (fun n : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto n ω / n) atTop := by
  exact fun h => StageClock.ae_le_liminf_distinctCountUpto_div hN law (sub_pos.2 hδ1)
    fun j => StageClock.mul_le_integral_distinctCountUpto N law (hN.one_le _) (h j)

/-- **E-V-43‴(c), the gain of a met stage** (V.43(c)). Every stage that meets the
budget adds at least `(1 − δe/(e − 1))·n_j` new derivations in expectation.

Reading: binders and "meets" as `ae_tendsto_log_distinctCountUpto_of_budget`; `n_j = N_{j+1} − N_j`;
"new derivations added by stage `j`" is `𝔼 U(N_{j+1}) − 𝔼 U(N_j)`. Only stage `j` is assumed to meet
it, no earlier stage. `0 ≤ δ` is assumed in place of the usual `0 < δ`, and `δ < 1` is not needed
(for `δ ≥ 1 − 1/e` the bound is not positive). -/
theorem sub_le_integral_sub_distinctCountUpto_of_budget {V : Type} [Fintype V] (G : Skeleton V) (s :
    V) (N : ℕ → ℕ)
    (σc : ℝ) (hN : StageClock.IsSlackCheckpoints N σc)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (δ : ℝ) (hδ0 : 0 ≤ δ) :
    ∀ j : ℕ, (StageClock.runDrawFamily N law (N (j + 1))).repeatFraction ≤ δ →
      (1 - δ * Real.exp 1 / (Real.exp 1 - 1)) * ((N (j + 1) : ℝ) - N j) ≤
        (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω
            ∂StageClock.sweepMeasure N law) -
          ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω ∂StageClock.sweepMeasure N law
              := by
  exact fun j h => (StageClock.sub_le_integral_sub_distinctCountUpto hN law hδ0 j
    (StageClock.mul_le_integral_distinctCountUpto N law (hN.one_le _) h)).2

/-! #### V.43(d), V.43(e)′–‴ — the per-stage clauses at Laps -/

/-- **The decorated powered sum** `Ỹ_β` (a definition local to this file, V.43(d)): the powered sum
of order `β` (`Skeleton.poweredSum`) of the decorated skeleton's rows `σ.rows P` on the decorated
skeleton `σ.replicate` from each start label `⟨s, v⟩`, mixed over the start labels with the `β`-th
powers of their weights `σ.startLaw s v` — the powered sum of the decorated law of the forced law
(the decorated derivations from distinct start labels are distinct). -/
noncomputable def decoratedPoweredSum {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (σ : Laps.DecoratedSkeleton G) (P : G.ProdFun) (β : ℝ) (s : V) :
    ℝ≥0∞ :=
  ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
    σ.replicate.poweredSum (σ.rows P) β ⟨s, v⟩

/-- **Every derivation enters every forced component at most `K` times** (an abbreviation, local to
this file, of the library `Laps.EntriesAtMost`, V.43(e)′–‴): for every forced component `C` and
every derivation from `s`, the entries into `C` (`Skeleton.entryCount`, summed over the rules of
`C`; the start counts when it lies in `C`) number at most `K`. -/
abbrev EntriesAtMost {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (s : V) (K : ℕ) : Prop :=
  Laps.EntriesAtMost σ s K

/-- **No fresh reference on a pass loop** in a cyclic component `C` (an abbreviation, local to this
file, of the library `Laps.NoFreshOnPassLoop`, V.43(e)′, ‴): no production `p` of an exit-free rule
`R` of `C` with at least two in-component children (`Laps.inComponentChildren`) has an exit-free
child `S` from which `R` is reached by steps between exit-free rules — that is, no exit-free rule of
`C` lies on a cycle of exit-free rules through a production with a second in-component child. -/
abbrev NoFreshOnPassLoop {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (C : G.CycComponent) : Prop :=
  Laps.NoFreshOnPassLoop G C

/-- **Every forced prefix carries at most `R_C` forced stays** (an abbreviation, local to this file,
of the library `Laps.IsForcedStayBound`, V.43(e)′): every labelled derivation of positive likelihood
under the rows `σ.rows P`, rooted at a rule `T` of a cyclic component `C` with an entry label
(`σ.entryFactor T v ≠ 0`), has at most `R C` forced stays of `C`. Leaving a component is final, so
the nodes of `C` in such a derivation are the entry's forced prefix and its unforced tail in `C`
(the tail, at count `0`, makes no forced stay). -/
abbrev IsForcedStayBound {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (P : G.ProdFun) (R : G.CycComponent → ℕ) : Prop :=
  Laps.IsForcedStayBound σ P R

/-- **The forced-stay density exponent** `D̄` (an abbreviation, local to this file, of the library
`Laps.forcedStayDensityExponent`, V.43(e)′): `D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw`, the sum over the
cyclic components, `π_C` the least stays-mass of an exit rule of `C` (`Laps.leastExitRuleStayMass`)
and `S_sw` the switch term (`Laps.switchTerm`). -/
noncomputable abbrev forcedStayDensityExponent {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (σ : Laps.DecoratedSkeleton G) (P : G.ProdFun) (s : V) (K : ℕ)
    (R : G.CycComponent → ℕ) : ℝ :=
  Laps.forcedStayDensityExponent σ P s K R

/-- **E-V-43(d), the finite-horizon ceiling at every setting** (V.43(d), with V.D20, V.37(a),
II.18(a)). Let `μ` be the forced law at a setting and `μ̃` its decorated
law; write `Ỹ_β` for the powered sum of order `β` of `μ̃` from the decorated start, mixed over the
start labels with their entry weights. For every `β ∈ (0, 1]` and every `x ≥ 1`:
`ν_μ(x) ≤ x^β Ỹ_β`.

Reading: `μ = σ.forcedLaw P hPp s` at any setting `σ` (ranges and switch) and any proper
subcritical base `P`; `ν_μ` is `StageClock.lawCountingFunction` (the number of derivations of
mass at least `1/x`), read in `ℝ≥0∞`; `Ỹ_β` is `decoratedPoweredSum σ P β s`: the decorated law is
the start-weighted mixture of the derivation laws of `σ.rows P` on `σ.replicate`, so its powered
sum is `Σ_v w_v^β Y_β(⟨s, v⟩)`, `w_v = σ.startLaw s v` (in `ℝ≥0∞`, possibly `⊤`).

Widened: strict positivity of `P` is not read (the bound is a property of every proper subcritical
base); every horizon `x > 0` is admitted, not only `x ≥ 1`. -/
theorem lawCountingFunction_forcedLaw_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s
    : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : ℝ) (hx : 0 < x) :
    (StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x : ℝ≥0∞) ≤
      ENNReal.ofReal x ^ β * decoratedPoweredSum σ P β s := by
  exact Laps.DecoratedSkeleton.lawCountingFunction_forcedLaw_le σ hPp hPsub s hβ0 hβ1 hx

/-- **E-V-43(d), the finite-horizon exponent** (V.43(d), with V.18). Hence
`ζ ≤ β + ln Ỹ_β / ln x` for the exponent read at the horizon `x`.

Reading: as `lawCountingFunction_forcedLaw_le`; the exponent at the horizon `x` is
`ln ν_μ(x) / ln x` (V.18's `ζ` at a real horizon; at `x = 1` both quotients read `0`); `ln Ỹ_β` is
read through `toReal` under the hypothesis `Ỹ_β < ⊤` (where `Ỹ_β = ⊤` the bound says nothing);
stated for every `β ∈ (0, 1]` and every `x ≥ 1`.

Widened: strict positivity of `P` is not read. -/
theorem log_lawCountingFunction_forcedLaw_div_le {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : ℝ) (hx : 1 ≤ x)
    (hY : decoratedPoweredSum σ P β s ≠ ⊤) :
    Real.log (StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x) / Real.log x ≤
      β + Real.log (decoratedPoweredSum σ P β s).toReal / Real.log x := by
  exact Laps.DecoratedSkeleton.log_lawCountingFunction_forcedLaw_div_le σ hPp hPsub s hβ0 hβ1 hx
    hY

/-- **E-V-43(d), the exponent of the forced law is at most the decorated grammar's** (V.43(d), with
II.11 on the decorated skeleton). `β*(μ) ≤ β*(μ̃)`, the decorated
grammar's exponent.

Reading: `β*(μ)` is the law-level critical order `StageClock.lawCriticalOrder` of the forced
law (in `EReal`); `β*(μ̃)` is the exponent of the decorated law from the decorated start, mixed over
the start labels: the powered sum of the mixture is finite exactly where every start label of
positive weight has a finite powered sum, so it is the largest, over the start labels `v` with
`σ.startLaw s v ≠ 0`, of the rows' critical order `Skeleton.criticalOrder` of
`σ.rows P` on `σ.replicate` from `⟨s, v⟩` (II.11's exponent without the junk floor of
`discoveryExponent`).

Widened: strict positivity of `P` is not read. -/
theorem lawCriticalOrder_forcedLaw_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ : Laps.DecoratedSkeleton G) :
    StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) ≤
      ⨆ (v : σ.Label) (_ : σ.startLaw s v ≠ 0),
        σ.replicate.criticalOrder (σ.rows P) ⟨s, v⟩ := by
  exact Laps.DecoratedSkeleton.lawCriticalOrder_forcedLaw_le σ hPp hPsub s

/-- **E-V-43(e)′, a bounded forced-stay count per forced prefix** (V.43(e)′, with V.D20). Suppose
that for every forced `C` whose largest count `L_C + W_C − 1` is at least `2`
no exit-free rule of `C` lies on a cycle of exit-free rules of `C` through a production with a
second in-component child (no fresh reference on a pass loop). Then every forced prefix in `C`
carries at most `R_C` forced stays, `R_C` finite and set by the range and the skeleton.

Reading: the pass-loop clause is `NoFreshOnPassLoop G C` at every component with
`2 ≤ L_C + W_C − 1` (such a component is forced); "every forced prefix carries at most `R_C`
forced stays" is `IsForcedStayBound σ P R`: every labelled derivation of positive likelihood rooted
at an entry label of a rule of `C` has at most `R C` forced-stay applications of `C`
(`Laps.forcedStayCount`);
"set by the range and the skeleton" is the order of the quantifiers: one `R` for every law `P`.

Widened: the entry bound `K` is not read (the count is per prefix); no hypothesis
on `P` is read
(positive likelihood forces every application to be allowed, a property of the setting alone). -/
theorem exists_isForcedStayBound {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (σ : Laps.DecoratedSkeleton G)
    (hpass : ∀ C : G.CycComponent, 2 ≤ σ.minimum C + σ.width C - 1 → NoFreshOnPassLoop G C) :
    ∃ R : G.CycComponent → ℕ, ∀ P : G.ProdFun, IsForcedStayBound σ P R := by
  exact Laps.DecoratedSkeleton.exists_isForcedStayBound hpass

/-- **E-V-43(e)′, the density bound** (V.43(e)′, with V.D20, V.37(a)). Suppose
every derivation from `s` enters every forced component at most `K` times and every forced prefix
in `C` carries at most `R_C` forced stays. Then `μ(τ) ≤ e^{D̄} P(τ)` for every derivation `τ`, with
`D̄ := Σ_C K · R_C · ln(1/π_C) + S_sw`, `π_C` the least mass the caller's row of an exit rule of `C`
puts on its stays and `S_sw` the switch term.

Reading: `μ = σ.forcedLaw P hPp s`, `P(τ)` the base law `G.derivationMeasure P hPp s`; the entry
bound is `EntriesAtMost σ s K`; the forced-stay bound is `IsForcedStayBound σ P R` (supplied under
the pass-loop clause by `exists_isForcedStayBound`); `D̄` is `forcedStayDensityExponent σ P s K R`;
the switch term `S_sw`, a sum along the labelled path above the cyclic components, is read as the
constant `Laps.switchTerm`, the sum over every acyclic rule reachable from `s` that reaches a cyclic
component (each such rule is on a labelled path at most once, so it bounds every path's sum; the
bound is therefore read at the worst labelled path).

Widened: the pass-loop clause enters only through the forced-stay bound `R`,
which is a hypothesis
here (every valid `R` gives the bound); admissibility is not read. -/
theorem forcedLaw_singleton_le_exp_mul {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G) (K : ℕ)
    (hK : EntriesAtMost σ s K) (R : G.CycComponent → ℕ) (hR : IsForcedStayBound σ P R) :
    ∀ τ : G.Derivation s, σ.forcedLaw P hPp s {τ} ≤
      ENNReal.ofReal (Real.exp (forcedStayDensityExponent σ P s K R)) *
        G.derivationMeasure P hPp s {τ} := by
  exact fun τ =>
    Laps.DecoratedSkeleton.forcedLaw_singleton_le_exp_mul G s P hPp hPpos hPsub σ K hK R hR τ

/-- **E-V-43(e)‴, the exponent is kept under a bounded forced-stay count** (V.43(e)‴, with V.17(a)).
Suppose every derivation from `s` enters every forced component at most
`K` times, and no fresh reference lies on a pass loop of any forced `C` with
`L_C + W_C − 1 ≥ 2`. Then `β*(μ) = β*(P)`.

Reading: hypotheses as `exists_isForcedStayBound` and `forcedLaw_singleton_le_exp_mul`
(`EntriesAtMost σ s K`, the pass-loop clause `NoFreshOnPassLoop`); `β*` of both laws is the
law-level critical order `StageClock.lawCriticalOrder` (in `EReal`; at the base law the rows'
critical order, `lawCriticalOrder_derivationMeasure`).

Widened: admissibility is not read. -/
theorem lawCriticalOrder_forcedLaw_eq_derivationMeasure {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G) (K : ℕ)
    (hK : EntriesAtMost σ s K)
    (hpass : ∀ C : G.CycComponent, 2 ≤ σ.minimum C + σ.width C - 1 → NoFreshOnPassLoop G C) :
    StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) =
      StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) := by
  exact Laps.DecoratedSkeleton.lawCriticalOrder_forcedLaw_eq_derivationMeasure G s P hPp hPpos hPsub
    σ K hK hpass

/-- **E-V-43(e)″, bounded entries never lower the exponent** (V.43(e)″, with V.37(b)). Under the
entry bound alone (every derivation from `s` enters every forced component at most
`K` times, no pass-loop clause), `β*(μ) ≥ β*(P)`.

Reading: `μ = σ.forcedLaw P hPp s` at any setting `σ`, `P(τ)` the base law
`G.derivationMeasure P hPp s`; the entry bound is `EntriesAtMost σ s K` (the entries
`Skeleton.entryCount` into every forced component, summed over its rules, at most `K` on every
derivation from `s`); `β*` of both laws is the law-level critical order
`StageClock.lawCriticalOrder` (in `EReal`), as in `lawCriticalOrder_forcedLaw_eq_derivationMeasure`.

Widened: admissibility is not read. -/
theorem lawCriticalOrder_derivationMeasure_le_forcedLaw {V : Type} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (s : V) (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G) (K : ℕ)
    (hK : EntriesAtMost σ s K) :
    StageClock.lawCriticalOrder (G.derivationMeasure P hPp s) ≤
      StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) := by
  exact Laps.lawCriticalOrder_derivationMeasure_le_forcedLaw G s P hPp hPpos hPsub σ K hK

/-- **E-V-43(e)′, the ramp's finite-horizon clause at Laps** (V.43(e)′, with V.17(c′), V.18,
II.18(a)). Under a bounded forced-stay count, V.17(c′) holds verbatim with `D̄` in
place of `D_∞(μ_j‖P)`: `ζ ≤ β (1 + D̄/ln x) + ln Y_β(P)/ln x` for every `β ∈ (β*(P), 1]`.

Reading: hypotheses as `forcedLaw_singleton_le_exp_mul` (`EntriesAtMost σ s K`, `IsForcedStayBound σ
P R`; `D̄` is `forcedStayDensityExponent σ P s K R`); `ζ` is the exponent at a real horizon `x ≥ 1`,
`ln ν_μ(x) / ln x` with `ν_μ` `StageClock.lawCountingFunction` of `μ = σ.forcedLaw P hPp s`
(V.18's `ζ`, as `log_lawCountingFunction_forcedLaw_div_le`; at `x = 1` the quotients read `0`);
`Y_β(P)` is `G.poweredSum P β s`, read through `toReal` (finite for `β > β*(P)`); `β*(P)` is
`G.discoveryExponent P s`, as in `lawStageExponent_stageLaws_le_maxDensityRatio`.

Widened: the pass-loop clause enters only through the forced-stay bound `R`, a
hypothesis here
(supplied by `exists_isForcedStayBound`); admissibility is not read. -/
theorem log_lawCountingFunction_div_le {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s :
    V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G) (K : ℕ)
    (hK : EntriesAtMost σ s K) (R : G.CycComponent → ℕ) (hR : IsForcedStayBound σ P R) :
    ∀ β : ℝ, G.discoveryExponent P s < β → β ≤ 1 → ∀ x : ℝ, 1 ≤ x →
      Real.log (StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x) / Real.log x ≤
        β * (1 + forcedStayDensityExponent σ P s K R / Real.log x) +
          Real.log (G.poweredSum P β s).toReal / Real.log x := by
  exact Laps.DecoratedSkeleton.log_lawCountingFunction_div_le G s P hPp hPpos hPsub σ K hK R hR

/-- **Witness skeleton of V.43‴** (local to this file): rules `S = 0`, `A = 1`; `S → ⟨S⟩⟨A⟩ | b`,
`A → c⟨A⟩ | a` (productions `0`, `1` in the order written; terminals are not modelled). Two
cyclic components, `{S}` and `{A}`; `S` reaches `A`, not the reverse. -/
abbrev forcedDensityGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p.val = 0 ∧ (R = 0 ∨ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-43‴, witness: a forced law's density ratio can be infinite** (V.43‴). On `S → ⟨S⟩⟨A⟩ | b`,
`A → c⟨A⟩ | a` at minimum one and width one on `A`, after `k` entries into `A` the forced law's
density ratio against the base is `q^{−k}`, `q` the caller's stay probability at `A`; so the ratio
is unbounded. The argument that keeps the base's discovery exponent for the ramp needs bounded
factors and does not apply to Laps; `witness_forcedExponentGrammar_lawCriticalOrder_lt` is a forced
law whose exponent does move.

Reading: the skeleton is `forcedDensityGrammar` (`s = S = 0`, `A = 1`); the base `P` is proper,
strictly positive and subcritical, `q = P(c⟨A⟩ | A)` is `P 1 0`; the setting has minimum `1` on the
component `{A}` and `0` on `{S}`, width `1` everywhere, switch off. "Entries into `A`" are
`Skeleton.entryCount {A} A`. "After `k` entries the ratio is `q^{−k}`" is read at every
derivation the forced law charges (the others, an `A`-piece without a stay, have forced mass `0`):
its forced mass is `q^{−k}` times its base mass; for every `k` such a derivation exists (the `k`
stays of `S`, each `A`-piece `c a`); and the largest density ratio
`RepeatPenalty.maxDensityRatio` is `⊤`. -/
theorem witness_forcedDensityGrammar_maxDensityRatio_eq_top (P : forcedDensityGrammar.ProdFun) (hPp
    : forcedDensityGrammar.IsProperLaw P)
    (hPpos : forcedDensityGrammar.IsPositiveLaw P) (hPsub : forcedDensityGrammar.IsSubcriticalLaw P)
        :
    Condensation.cycComponents forcedDensityGrammar = {{0}, {1}} ∧
    (∀ τ : forcedDensityGrammar.Derivation 0,
      (⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton forcedDensityGrammar).forcedLaw P hPp 0 {τ} = 0 ∨
      (⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton forcedDensityGrammar).forcedLaw P hPp 0 {τ} =
        ENNReal.ofReal ((P 1 0)⁻¹ ^ forcedDensityGrammar.entryCount {1} 1 τ) *
          forcedDensityGrammar.derivationMeasure P hPp 0 {τ}) ∧
    (∀ k : ℕ, ∃ τ : forcedDensityGrammar.Derivation 0, forcedDensityGrammar.entryCount {1} 1 τ = k ∧
      (⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton forcedDensityGrammar).forcedLaw P hPp 0 {τ} ≠ 0) ∧
    RepeatPenalty.maxDensityRatio
      ((⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton forcedDensityGrammar).forcedLaw P hPp 0)
      (forcedDensityGrammar.derivationMeasure P hPp 0) = ⊤ := by
  exact ForcedDensityWitness.forcedLaw_densityRatio P hPp hPpos hPsub

/-- **E-V-43, witness: the exponent can be kept where the ratio is infinite** (V.43, V.43‴). On
`forcedDensityGrammar`, at minimum one and width one on `A`, the forced law and the base have the
same powered sum at every order `β > 0`, so the same critical order: the exponent is kept.

Reading: base and setting as in `witness_forcedDensityGrammar_maxDensityRatio_eq_top`; the powered
sum of a law `μ` on `Der(S)` is `Σ_τ μ{τ}^β`, in `[0, ∞]`; the critical order is
`StageClock.lawCriticalOrder`, the infimum of the orders at which the sum is finite. -/
theorem witness_forcedDensityGrammar_lawCriticalOrder_eq (P : forcedDensityGrammar.ProdFun)
    (hPp : forcedDensityGrammar.IsProperLaw P) (hPpos : forcedDensityGrammar.IsPositiveLaw P)
    (hPsub : forcedDensityGrammar.IsSubcriticalLaw P) :
    (∀ β : ℝ, 0 < β →
      ∑' τ,
        (⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton forcedDensityGrammar).forcedLaw P hPp 0 {τ} ^ β =
        ∑' τ, forcedDensityGrammar.derivationMeasure P hPp 0 {τ} ^ β) ∧
    StageClock.lawCriticalOrder
        ((⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩ :
          Laps.DecoratedSkeleton forcedDensityGrammar).forcedLaw P hPp 0) =
      StageClock.lawCriticalOrder (forcedDensityGrammar.derivationMeasure P hPp 0) := by
  exact ForcedDensityWitness.lawCriticalOrder_forcedLaw_eq P hPp hPpos hPsub

/-- **E-V-44, statelessness** (V.44, V.D26). The stage laws are a function of
`(B, δ, (N_i))` and the run's caps (node, head, walk, step); a pause and a resume are the same
sweep; workers sharing a count draw in parallel; the caller's call size does not enter.

Reading: the lap sweep's own stage laws, `Laps.forcedStageLaws G s P hPp hprob mode stepCap N`: the
stage recursion `StageSearch.stageLaws` started at the unforced setting
`Laps.DecoratedSkeleton.unforced G` (V.D24's base setting), on the stage data
`Laps.stageSearchInput` (V.D24's candidate steps in their tie order, the head-exact reading at
`Ramp.stageReadHead` against the history built from the clock and the earlier outcomes as the
certificate, the collision reading and its history-only part as the steer, the expected size as the
cost), with the forced law of every setting as the law map; `δ` and the node cap are the mode, the
step cap `stepCap`. `hprob` (the forced law is a probability law at every setting) is an argument
`forcedStageLaws` takes; it holds at every proper subcritical base
(`forcedLaw_proper_lawMeanSize_lt_top`). The theorem: stage `j`'s law is the same at two clocks
agreeing at `N_0, …, N_{j+1}`. The function-of-the-inputs clause is the definition
(`forcedStageLaws` takes no draw). The head cap and the walk cap of an implementation are not
modelled: the readings are the exact values, which every certified bracket contains. Pause/resume,
parallel workers and the call size are the run's law being
`StageClock.sweepMeasure N (forcedStageLaws …)`, indexed by the count alone, and have no statement
of their own. -/
theorem forcedStageLaws_congr_clock {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    [DecidableEq (G.Derivation s)] (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hprob : ∀ σ : Laps.DecoratedSkeleton G, IsProbabilityMeasure (σ.forcedLaw P hPp s))
    (mode : StageSearch.SearchMode) (stepCap : ℕ) (N N' : ℕ → ℕ) (j : ℕ)
    (hN : ∀ i ≤ j + 1, N i = N' i) :
    Laps.forcedStageLaws G s P hPp hprob mode stepCap N j =
      Laps.forcedStageLaws G s P hPp hprob mode stepCap N' j := by
  exact Laps.forcedStageLaws_congr_clock P hPp hprob mode stepCap hN

/-! #### V.46–V.49 — the forced law's support, its skeleton, the pair system -/

/-- **E-V-47, the support of a stage law** (V.47, with V.D21). Outside the support the forced law is
zero; on the support it is positive. The support is the set of derivations in which, from every
entry into a cyclic component `C`, some in-component path has at least `L_C` forced stays, less the
derivations that enter no cyclic component when the switch is on.

Reading: the support is `Laps.DecoratedSkeleton.forcedSupport σ s`, defined from the structure of
the derivation alone (never from `P` or the law): every entry below the root meets its component's
minimum (`DecoratedSkeleton.EntriesMeet`), a cyclic start meets its own (`maxForcedStays`), and with
the switch on, an acyclic start and a cyclic component reachable from it, the derivation visits a
cyclic component (`VisitsCyclic`; "enter no cyclic component" read as visiting none; at a cyclic
start, or with no cyclic component reachable, this condition is empty, as the reach bit is then
inert). The stage law `μ_j` is the forced law of the installed setting; the theorem is stated at
every setting, for a proper, strictly positive, subcritical base. `P` is assumed strictly positive
because the support does not read `P`, while a derivation that uses a production of probability zero
has forced mass zero. -/
theorem forcedLaw_pos_iff_mem_forcedSupport {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hP : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G) (τ : G.Derivation s) :
    (0 < σ.forcedLaw P hPp s {τ} ↔ τ ∈ σ.forcedSupport s) ∧
      (σ.forcedLaw P hPp s {τ} = 0 ↔ τ ∉ σ.forcedSupport s) := by
  exact ⟨Laps.DecoratedSkeleton.forcedLaw_singleton_pos_iff hPp hP hPsub τ,
    Laps.DecoratedSkeleton.forcedLaw_singleton_eq_zero_iff hPp hP hPsub τ⟩

/-- **E-V-49, a grammar without a reachable cyclic component** (V.49, with V.D25). When no cyclic
component is reachable from `s`, every stage law of Laps is `P`: nothing is forced.

Reading: "no cyclic component reachable" is `Condensation.IsAcyclicBelow G s` (as
`diversity_acyclicBelow_leastCollision`); the stage laws are the lap sweep's own,
`Laps.forcedStageLaws G s P hPp hprob mode stepCap N` (as `forcedStageLaws_congr_clock`, every mode,
step cap and clock); "is `P`" is equality with the base derivation law
`G.derivationMeasure P hPp s`. `hprob` is an argument `forcedStageLaws` takes, as in
`forcedStageLaws_congr_clock`. The finiteness of `Der(s)` is I.5(a) and
`diversity_acyclicBelow_leastCollision`'s first conjunct. -/
theorem forcedStageLaws_eq_derivationMeasure_of_isAcyclicBelow {V : Type} [Fintype V] [DecidableEq
    V] (G : Skeleton V) (s : V)
    [DecidableEq (G.Derivation s)] (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (hprob : ∀ σ : Laps.DecoratedSkeleton G, IsProbabilityMeasure (σ.forcedLaw P hPp s))
    (hacyc : Condensation.IsAcyclicBelow G s) (mode : StageSearch.SearchMode) (stepCap : ℕ)
    (N : ℕ → ℕ) (j : ℕ) :
    (Laps.forcedStageLaws G s P hPp hprob mode stepCap N j :
        Measure (G.Derivation s)) = G.derivationMeasure P hPp s := by
  exact Laps.forcedStageLaws_eq_derivationMeasure_of_isAcyclicBelow hPp hPsub hprob hacyc
    mode stepCap N j

/-- **E-V-48, the cross collision mass on the pair skeleton** (V.48, with V.D22). For two forced
laws, the cross collision mass is the tree total of II.D22 on the pair skeleton, at the coefficient
`μ̃(p, c | R, ℓ) · μ̃′(p, c′ | R, ℓ′)` (the decorated rows on each side).

Reading: the two forced laws are those of two settings `σ, σ'` at one base `P` (proper,
subcritical), from `s`; the cross collision mass is `Occupancy.crossCollisionMass` (II.D22,
`Σ_τ μ{τ} ν{τ}`); the pair skeleton is `CrossCollision.pairSkeleton G (fun _ => σ.Label)
(fun _ => σ'.Label)`, its coefficient `CrossCollision.pairCoeff (σ.rows P) (σ'.rows P)` and its
tree total `CrossCollision.pairCrossSum`. The forced law draws its start label by
`Laps.DecoratedSkeleton.startLaw`, so the tree total is read at the start pair `⟨s, (v, v')⟩`
weighted by the two start weights. The rows are the decorated skeleton's rows on the replicating
duplication (zero off the allowed productions), the form `forcedLaw` reads. -/
theorem crossCollisionMass_forcedLaw {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (σ σ' : Laps.DecoratedSkeleton G) :
    Occupancy.crossCollisionMass (σ.forcedLaw P hPp s) (σ'.forcedLaw P hPp s) =
      ∑ v : σ.Label, ∑ v' : σ'.Label,
        ENNReal.ofReal (σ.startLaw s v) * ENNReal.ofReal (σ'.startLaw s v') *
          CrossCollision.pairCrossSum (σ.rows P) (σ'.rows P) ⟨s, (v, v')⟩ := by
  exact Laps.DecoratedSkeleton.crossCollisionMass_forcedLaw hPp hPsub σ σ' s

/-- **E-V-48, the row sums of the pair system** (V.48, with V.D22). The row sums of the pair
coefficient are `Σ_p μ(p | R, ℓ) μ′(p | R, ℓ′) ≤ 1` (each factor at most one).

Reading: at every state `x = ⟨R, (ℓ, ℓ')⟩` of the pair skeleton, the sum of
`CrossCollision.pairCoeff (σ.rows P) (σ'.rows P) x` over its productions equals the sum over the
productions `p` of `R` of the two decorated rows summed over their child labels (`μ(p | R, ℓ)`,
the restricted row, `Laps.DecoratedSkeleton.keepRow_keptSet_eq_sum_rows`), and is at most one.
One base `P`, proper; two settings. -/
theorem sum_pairCoeff_rows_le_one {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (σ σ' : Laps.DecoratedSkeleton G)
    (x : Σ _ : V, σ.Label × σ'.Label) :
    ∑ e : (CrossCollision.pairSkeleton G (fun _ => σ.Label) (fun _ => σ'.Label)).Production x,
        CrossCollision.pairCoeff (σ.rows P) (σ'.rows P) x e =
      ∑ p : G.Production x.1,
        (∑ c : ReplicatingDuplication.ValueTuple G (fun _ => σ.Label) p,
            σ.rows P ⟨x.1, x.2.1⟩ ⟨p, c⟩) *
          ∑ c' : ReplicatingDuplication.ValueTuple G (fun _ => σ'.Label) p,
            σ'.rows P ⟨x.1, x.2.2⟩ ⟨p, c'⟩ ∧
    ∑ e : (CrossCollision.pairSkeleton G (fun _ => σ.Label) (fun _ => σ'.Label)).Production x,
        CrossCollision.pairCoeff (σ.rows P) (σ'.rows P) x e ≤ 1 := by
  exact ⟨CrossCollision.sum_pairCoeff (σ.rows P) (σ'.rows P) x,
    CrossCollision.sum_pairCoeff_le_one (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1)
      (Laps.DecoratedSkeleton.isProperLaw_rows hPp.1) x⟩

/-- **E-V-46, the door share vector prices the decorated rows** (V.46, with V.D20). The
probabilities of the decorated skeleton are the pricing output at the share vector the chart reads
off them (their door share vector, a theorem's object, never formed;
`chart_installedShares_eq_maskedRows_unique`), and the forced law is the image of that output under
forgetting the labels: Laps draws from the decorated rows, and the law of the draws is the forced
law.

Reading: the family's charge is `γ` with `G.IsAdmissibleGrammar s γ`; the decorated skeleton is
`σ.skeleton` (the replicating duplication masked to the allowed productions), its lifted charge
`σ.liftedCharge γ`, the door share vector `σ.installedShares γ P` (the chart's read-off) and the
pricing output at them `σ.skeleton.chart (σ.liftedCharge γ) (σ.installedShares γ P)`; its
derivation law from a copy is `Skeleton.rowsMeasure` (the derivation measure at proper rows,
JUNK zero otherwise). Forgetting the labels of a skeleton derivation is the library composite
`Skeleton.maskForget σ.allowedKept` (the allowed set as a kept set; into the replicating
duplication; `Option`-valued) followed by `ReplicatingAnnotation.eraseValues`. The start is drawn
from `Laps.DecoratedSkeleton.startLaw` (the entry window at a cyclic start, the bit `switch` at an
acyclic one). The pushforward identity is stated on every set `A` of derivations of `G` from `s`,
through the preimage of `some '' A` (no measurable structure on `Option` is used): this is the
equality of the forced law with the start-weighted image measure. -/
theorem forcedLaw_eq_sum_rowsMeasure_chart_installedShares {V : Type} [Fintype V] [DecidableEq V] (G
    : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (σ : Laps.DecoratedSkeleton G)
    (A : Set (G.Derivation s)) :
    σ.forcedLaw P hPp s A =
      ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) *
        σ.skeleton.rowsMeasure (σ.skeleton.chart (σ.liftedCharge γ) (σ.installedShares γ P))
          ⟨s, v⟩
          {u | ∃ τ ∈ A, (σ.replicate.maskForget σ.allowedKept u).map
            (fun w => (ReplicatingAnnotation.eraseValues w : G.Derivation s)) = some τ} := by
  exact Laps.DecoratedSkeleton.forcedLaw_eq_sum_rowsMeasure_chart_installedShares G s γ hadm P hPp
    hPpos hPsub σ A

end Laps


/-! ### V.24(k)–(m), V.24′ — the gap criterion, the cost at every base; W-V.24′, W-V.24″ -/

section GapCriterion

/-- **The per-node rate of a completed return** (a definition local to this file, built from library
objects): for a completed return `ρ` at a rule `R` inside a set of rules `C`
(`Skeleton.CompletedReturn`: the path from the root to the distinguished hole at `R`, inside `C`,
every subtree hanging off it complete), `ln(u)/ν` with `u` the product of the rows `Q` over the
return's production nodes (`BlockLift.Fragment.nodeProd`, the hanging subtrees included) and `ν`
its size (`CompletedReturn.size`, the nodes on the path and on the hanging subtrees). JUNK VALUE
`0` at the degenerate return of size `0`, which no statement reads. -/
noncomputable abbrev returnRate {V : Type*} [Fintype V] {G : Skeleton V} (Q : G.ProdFun)
    {C : Finset V} {R : V} (ρ : G.CompletedReturn C R) : ℝ := ρ.perNodeRate Q

/-- **The heaviest per-node rate of a set of rules** (a definition local to this file, built from
library objects): the supremum, in `EReal`, of `returnRate Q ρ` over the completed returns `ρ` of
positive size at the rules of `C`. VALUE `⊥` when there is none. -/
noncomputable abbrev heaviestReturnRate {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (C : Finset V) : EReal := Skeleton.heaviestPerNodeRate G Q C

/-- **E-V-24(k), the floor** (V.24(k), with II.D9, II.D12, II.22(a)). For a
reachable rigid component `C` let its per-node rate be `ln(u_C)/ν_C`, with `u_C` the product of its
rows along one turn of its cycle and `ν_C` the nodes per turn — the cycle's own nodes and those of
the single-derivation subtrees hanging off them. Then `𝒫(1) ≥ ln(u_C)/ν_C` at every reachable
rigid component.

Reading: a productive grammar and a base (proper, strictly positive, subcritical rows `P`; every
base, full or cut) as in the section conventions; a reachable rigid component is a set `C` with
`Condensation.IsRigid G C` (II.D9; it carries `C ∈ cycComponents G`) and `ReachesSet G s C`; "one
turn" is read as any completed return `ρ` of positive size at any rule of `C`
(`Skeleton.CompletedReturn`), `ln(u_C)/ν_C` as `returnRate P ρ`: at a rigid component every such
return is `k ≥ 1` turns, with `k`-fold product and `k`-fold size, so every one carries the same
rate, and the hanging subtrees (one derivation each) are counted in both `u` and `ν`. `𝒫(1)` is
`G.pressure P s 1` (II.D8, in `EReal`).
Widened: properness and subcriticality are not assumed (the
floor holds at every strictly positive row assignment on a productive grammar). -/
theorem returnRate_le_pressure_of_isRigid {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V)
    (hG : G.Productive) (P : G.ProdFun) (hPpos : G.IsPositiveLaw P) :
    ∀ C : Finset V, Condensation.IsRigid G C → ReachesSet G s C →
      ∀ R ∈ C, ∀ ρ : G.CompletedReturn C R, 0 < ρ.size →
        (returnRate P ρ : EReal) ≤ G.pressure P s 1 := by
  exact fun C hC hreach R hR ρ hρ =>
    Skeleton.perNodeRate_le_pressure_of_reach hG hPpos hC.1 hreach hR ρ hρ
/-- **E-V-24(k), the zero gap** (V.24(k), with V.D19). `gap₁(P) = 0` exactly
when some reachable rigid component attains `𝒫(1)`.

Reading: as `returnRate_le_pressure_of_isRigid`; the gap is `G.orderOneGap P s` (V.D19), stated
under a cyclic reach (`¬ Condensation.IsAcyclicBelow G s`): without one V.D19 gives the gap no value
and the library `orderOneGap` reads a junk `0`. "Attains `𝒫(1)`" is: some completed return of
positive size at a rule of the component has per-node rate equal to `𝒫(1)` (all such returns carry
the same rate at a rigid component, `returnRate_le_pressure_of_isRigid`'s reading). -/
theorem orderOneGap_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    G.orderOneGap P s = 0 ↔
      ∃ C : Finset V, Condensation.IsRigid G C ∧ ReachesSet G s C ∧
        ∃ R ∈ C, ∃ ρ : G.CompletedReturn C R, 0 < ρ.size ∧
          (returnRate P ρ : EReal) = G.pressure P s 1 := by
  exact Skeleton.orderOneGap_eq_zero_iff hG hPp hPpos hPsub hcyc

/-- **E-V-24(k), a non-rigid component** (V.24(k), with II.D12, II.22(a)).
Every non-rigid reachable cyclic component has its own pressure at order one strictly above its
heaviest per-node rate.

Reading: as `returnRate_le_pressure_of_isRigid`; a non-rigid reachable cyclic component is `C :
G.CycComponent` (a member
of `Condensation.cycComponents G`) with `ReachesSet G s C.1` and `¬ Condensation.IsRigid G C.1`;
"its own
pressure at order one" is the component pressure `𝒫_C(1)` of II.D12, `G.componentPressure P C 1`
(read from the rules of `C`); "its heaviest per-node rate" is `heaviestReturnRate G P C.1`, the
supremum of the per-node rates `ln(u)/ν` over the completed returns of positive size at the rules
of `C` (the per-node rate of a turn, extended from the rigid case, where V.24(k) defines it). The
supremum is compared, so the inequality is strict even where no single return attains it.
Widened: every non-rigid cyclic component, reachable from a start or not, and
subcriticality is not assumed (the strict inequality is a fact about the component's own
rows). -/
theorem heaviestPerNodeRate_lt_componentPressure {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) :
    ∀ C : G.CycComponent, ¬ Condensation.IsRigid G C.1 →
      heaviestReturnRate G P C.1 < G.componentPressure P C 1 := by
  exact fun C hnr => Skeleton.heaviestPerNodeRate_lt_componentPressure hG hPp hPpos C hnr
/-- **E-V-24(k), a positive gap** (V.24(k), with V.D19, V.24(e)). Hence the gap
is positive, and (e) applies, at every base at which no reachable rigid component turns at the top
rate — at every base when no reachable cyclic component is rigid.

Reading: as `orderOneGap_eq_zero_iff` (under a cyclic reach); "turns at the top rate" is "attains
`𝒫(1)`" of `orderOneGap_eq_zero_iff`; "(e) applies" is the positivity of the gap, (e)'s hypothesis
(`size_orderOneGap_sweep_log_upper`), and is not restated. The second conjunct is the special case
in which no reachable cyclic component is rigid. -/
theorem orderOneGap_pos_of_forall_returnRate_ne {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ((∀ C : Finset V, Condensation.IsRigid G C → ReachesSet G s C →
        ∀ R ∈ C, ∀ ρ : G.CompletedReturn C R, 0 < ρ.size →
          (returnRate P ρ : EReal) ≠ G.pressure P s 1) →
      0 < G.orderOneGap P s) ∧
    ((∀ C ∈ Condensation.cycComponents G, ReachesSet G s C → ¬ Condensation.IsRigid G C) →
      0 < G.orderOneGap P s) := by
  exact ⟨fun h => Skeleton.orderOneGap_pos_of_forall_perNodeRate_ne hG hPp hPpos hPsub
      hcyc h, fun h => Skeleton.orderOneGap_pos_of_forall_not_isRigid hG hPp hPpos hPsub
      hcyc h⟩

/-- **Witness skeleton W-V.24′** (local to this file): rules `A = 0`, `B = 1`; `A → x⟨A⟩ | ⟨B⟩`,
`B → x⟨B⟩ | e` (productions `0`, `1` in the order written; terminals are not modelled): two rigid
cyclic components in series. -/
abbrev rigidSeriesGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p.val = 0 ∧ S = R) ∨ (R = 0 ∧ p.val = 1 ∧ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-24′, witness W-V.24′: a tie of rigid components in series** (V.24′, with V.D19). On
`A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at both stay outputs `3/5` the gap is zero —
both components are rigid and turn at the rate `ln(3/5)` — and length `n` has exactly `n − 1`
derivations, each of mass `(3/5)^{n−2}(2/5)²`: no derivation is heavy, so neither (e) nor (h)
applies.

Reading: the skeleton is `rigidSeriesGrammar`, the start `A = 0`; "at both stay outputs `3/5`" is
the rows `P` with `(3/5, 2/5)` at `A` and at `B` (pricing outputs, I.21: these rows are proper,
strictly positive and subcritical, so some share vector at any positive charge prices to them, and
the statement reads the rows only); "both components are rigid" is `Condensation.IsRigid` of `{0}`
and `{1}`; "turn at the rate `ln(3/5)`" is `returnRate P ρ = ln(3/5)` for every completed return of
positive size at the component's rule (`returnRate_le_pressure_of_isRigid`'s reading); the gap is
`orderOneGap P 0`; the length is `nodeCount` (the start node counted), the count of derivations of
size `n` is `Set.ncard` of the stratum (`n − 1` in `ℕ`, so `0` below `2`), their mass is
`Derivation.prob P`. "No derivation is heavy, so neither (e) nor (h) applies" follows from the count
and the masses (each carries `1/(n − 1)` of its length) and is not a separate proposition. The
sweep's cost there is that of `witness_rigidSeriesGrammar_size_floor` and
`witness_rigidSeriesGrammar_size_upper_tie`. -/
theorem witness_rigidSeriesGrammar_orderOneGap_eq_zero :
    ∀ P : rigidSeriesGrammar.ProdFun,
      (∀ e : rigidSeriesGrammar.Production 0, P 0 e = if e.val = 0 then 3 / 5 else 2 / 5) →
      (∀ e : rigidSeriesGrammar.Production 1, P 1 e = if e.val = 0 then 3 / 5 else 2 / 5) →
      Condensation.IsRigid rigidSeriesGrammar {0} ∧ Condensation.IsRigid rigidSeriesGrammar {1} ∧
      (∀ R : Fin 2, ∀ ρ : rigidSeriesGrammar.CompletedReturn {R} R, 0 < ρ.size →
        returnRate P ρ = Real.log (3 / 5)) ∧
      rigidSeriesGrammar.orderOneGap P 0 = 0 ∧
      ∀ n : ℕ,
        {τ : rigidSeriesGrammar.Derivation 0 | DerivationLaw.nodeCount τ = n}.ncard =
            n - 1 ∧
          ∀ τ : rigidSeriesGrammar.Derivation 0, DerivationLaw.nodeCount τ = n →
            Derivation.prob P τ = (3 / 5) ^ (n - 2) * (2 / 5) ^ 2 := by
  exact RigidSeriesWitness.rigid_series_witness

/-- **Witness skeleton W-V.24″** (local to this file): `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨T⟩ | e`,
`B → ⟨B⟩ | ⟨B⟩ | f`, `T → t` (rules `S = 0`, `A = 1`, `B = 2`, `T = 3`; productions numbered in the
order written; terminals are not modelled). `{A}` is a rigid cyclic component with two nodes per
turn, `{B}` a cyclic component that is not rigid. -/
abbrev evenSizeTieGrammar : Skeleton (Fin 4) where
  Production R := Fin (![2, 2, 3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val = 0 ∧ (S = 1 ∨ S = 3)) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-24(k), witness W-V.24″: two nodes per turn at the top rate** (V.24(k), with V.D19, II.D8).
On `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨T⟩ | e`, `T → t`, `B → ⟨B⟩ | ⟨B⟩ | f` at the unit base, `A`'s stay has
output `(5 − √17)/4 = 0.2192…`; a turn of `A` has the rate `ln((5 − √17)/4)/2`, over its two nodes;
that is `𝒫(1)`, so the order-one gap is zero. Every derivation of `S` through `A` has even length.

Reading: the skeleton is `evenSizeTieGrammar`, the start `S = 0`; the unit base is the pricing
output at the unit charge and the equal shares, whose rows are stated proper, strictly positive and
subcritical; the turn is the completed return `EvenSizeTieWitness.turn`, the stay of `A` with `T`
derived, of size `2`, and its rate is `returnRate`; the derivations through `A` are those applying
the production `0` at `S`. So a derivation of odd length goes through `B`; the sweep's cost is
`witness_evenSizeTieGrammar_sweep_cost`. -/
theorem witness_evenSizeTieGrammar_orderOneGap_eq_zero :
    (evenSizeTieGrammar.IsProperLaw
        (evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares) ∧
      evenSizeTieGrammar.IsPositiveLaw
        (evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares) ∧
      evenSizeTieGrammar.IsSubcriticalLaw
        (evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares) ∧
      evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares 1
        EvenSizeTieWitness.stayA = (5 - √17) / 4 ∧
      returnRate
        (evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares)
        EvenSizeTieWitness.turn = Real.log ((5 - √17) / 4) / 2 ∧
      evenSizeTieGrammar.pressure
        (evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares) 0
        1 = ((Real.log ((5 - √17) / 4) / 2 : ℝ) : EReal) ∧
      evenSizeTieGrammar.orderOneGap
        (evenSizeTieGrammar.chart evenSizeTieGrammar.unitCharge evenSizeTieGrammar.equalShares)
        0 = 0) ∧
    EvenSizeTieWitness.turn.size = 2 ∧
    ∀ ch, Even (DerivationLaw.nodeCount
      (Derivation.node (G := evenSizeTieGrammar) (R := 0) EvenSizeTieWitness.toA ch)) := by
  exact ⟨EvenSizeTieWitness.unit_witness, EvenSizeTieWitness.size_turn,
    EvenSizeTieWitness.even_nodeCount⟩

/-- **E-V-24′, witness W-V.24′: the tie in series costs a power of the count** (V.24′, with
V.24(m)(iii)). On `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at every base, every repeat measure and every
budget, the law of draw `n`, the draws counted from `1`, has expected length at least
`((1 − δ)/4)·√((1 − δ) n/4)` for all large `n`: fewer than `K²` derivations have length below `K`.

Reading: the skeleton is `rigidSeriesGrammar`, the start `A = 0`; a base is any proper, strictly
positive rows (they are subcritical), those of
`witness_rigidSeriesGrammar_orderOneGap_eq_zero`, where the gap is zero, among them; the rest as in
`size_sweep_size_floor_of_card_le`. At equal stay outputs the order is exact
(`witness_rigidSeriesGrammar_size_upper_tie`). -/
theorem witness_rigidSeriesGrammar_size_floor
    (P : rigidSeriesGrammar.ProdFun) (hPp : rigidSeriesGrammar.IsProperLaw P)
    (hPpos : rigidSeriesGrammar.IsPositiveLaw P)
    (Pm : ProbabilityMeasure (rigidSeriesGrammar.Derivation 0))
    (hPm : (Pm : Measure (rigidSeriesGrammar.Derivation 0)) =
      rigidSeriesGrammar.derivationMeasure P hPp 0)
    (R : RepeatMeasure (rigidSeriesGrammar.Derivation 0))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((1 - δ) / 4 * √((1 - δ) * (n + 1) / 4)) ≤
      lawMeanSize rigidSeriesGrammar 0 (CappedRamp.stageLaws CappedRamp.RatioCap.size
        Pm DerivationLaw.nodeCount R δ η N (StageClock.stageOf N n)) := by
  exact ZeroGapCostWitness.rigidSeries_size_floor hPp hPpos Pm hPm CappedRamp.RatioCap.size R
    hδ hδ1 hη hN

/-- **E-V-24′, witness W-V.24′: the square root is the order at the tie** (V.24′, with V.24(m)(iv)).
On `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at every base giving the two stays the same output, the
truncation tolerance fixed, there is one constant `C` such that at every repeat measure, every
budget and on every clock the stage law `μ_j` has expected length at most `C √(N_{j+1}/δ)`. With
`witness_rigidSeriesGrammar_size_floor` the expected length grows as the square root of the count:
both cyclic components are rigid, so a rigid reach does not make the cost linear.

Reading: the skeleton is `rigidSeriesGrammar`, the start `A = 0`; the stays are the productions `0`;
a base is any proper, strictly positive rows (they are subcritical), those of
`witness_rigidSeriesGrammar_orderOneGap_eq_zero`, where the gap is zero, among them; the bound is
read at the checkpoint `N_{j+1}`, the count at the end of stage `j`. -/
theorem witness_rigidSeriesGrammar_size_upper_tie
    (P : rigidSeriesGrammar.ProdFun) (hPp : rigidSeriesGrammar.IsProperLaw P)
    (hPpos : rigidSeriesGrammar.IsPositiveLaw P)
    (htie : P (0 : Fin 2) (0 : Fin 2) = P (1 : Fin 2) (0 : Fin 2))
    (Pm : ProbabilityMeasure (rigidSeriesGrammar.Derivation 0))
    (hPm : (Pm : Measure (rigidSeriesGrammar.Derivation 0)) =
      rigidSeriesGrammar.derivationMeasure P hPp 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : RepeatMeasure (rigidSeriesGrammar.Derivation 0)) (δ : ℝ), 0 < δ →
      δ < 1 → ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        lawMeanSize rigidSeriesGrammar 0 (CappedRamp.stageLaws CappedRamp.RatioCap.size
          Pm DerivationLaw.nodeCount R δ η N j) ≤ ENNReal.ofReal (C * √(N (j + 1) / δ)) := by
  obtain ⟨C, hC, h⟩ := ZeroGapCostWitness.rigidSeries_tie_size_le hPp hPpos htie Pm hPm hη
  exact ⟨C, hC, h CappedRamp.RatioCap.size⟩

/-- **E-V-24(k), witness W-V.24″: a zero gap and a logarithmic cost** (V.24(k), with V.24(m)(i)). On
`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨T⟩ | e`, `T → t`, `B → ⟨B⟩ | ⟨B⟩ | f` at every base the odd lengths are
spread, so along the sweep, at every repeat measure and every budget, strength, relative entropy,
frontier and expected length are `O(ln N)` and the expected number of nodes generated through `N` is
`Θ(N ln N)`. At the unit base the gap is zero.

Reading: the skeleton is `evenSizeTieGrammar`, the start `S = 0`; a base is any proper, strictly
positive rows (they are subcritical), the unit base of
`witness_evenSizeTieGrammar_orderOneGap_eq_zero`, where the gap is zero, among them; the conclusion
is that of `size_sweep_cost_of_spread`. -/
theorem witness_evenSizeTieGrammar_sweep_cost
    (P : evenSizeTieGrammar.ProdFun) (hPp : evenSizeTieGrammar.IsProperLaw P)
    (hPpos : evenSizeTieGrammar.IsPositiveLaw P)
    (Pm : ProbabilityMeasure (evenSizeTieGrammar.Derivation 0))
    (hPm : (Pm : Measure (evenSizeTieGrammar.Derivation 0)) =
      evenSizeTieGrammar.derivationMeasure P hPp 0)
    (R : RepeatMeasure (evenSizeTieGrammar.Derivation 0))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        sweepStrength evenSizeTieGrammar 0 Pm R δ η N (StageClock.stageOf N i) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (evenSizeTieGrammar.Derivation 0))
            (Pm : Measure (evenSizeTieGrammar.Derivation 0)) ≤
          ENNReal.ofReal (C * Real.log n) ∧
        (sweepFrontier evenSizeTieGrammar 0 Pm R δ η N (StageClock.stageOf N i) : ℝ) ≤
          C * Real.log n ∧
        lawMeanSize evenSizeTieGrammar 0 (CappedRamp.stageLaws CappedRamp.RatioCap.size
            Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i)) ≤
          ENNReal.ofReal (C * Real.log n)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (nodesUpto evenSizeTieGrammar 0 n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (nodesUpto evenSizeTieGrammar 0 n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount R δ η N) := by
  exact ZeroGapCostWitness.evenSizeTie_sweep_cost hPp hPpos Pm hPm CappedRamp.RatioCap.size R
    (fun F m lam J =>
      CappedRamp.RatioCap.size_cap_le_sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    hδ hδ1 hη

/-- **E-V-24(l), witness: a small floor does not rule out a stall** (V.24(l), with V.24(c)). On
V.22's grammar, at every base whose rows have V.22's form with `a > b`: for every `c` there is `K`
with `m_P(L) ≤ K (1 + ln N)` whenever `D_{<L} ≤ cN`, so the floor of V.24(l) is at most logarithmic
in the count; while the sweep's largest expected size used up to a checkpoint `N` is at least
`(1 − 5δ/4)² N/4 − O(1)` (`δ < 4/5`).

Reading: the objects are those of `witness_tiedBranchGrammar_lawMeanSize_linear` (the skeleton
`tiedBranchGrammar`, the rows, the sweep and the meaning of the last clause, which is its budget
clause) and of `lintegral_cond_mul_measure_eq_sub` (`m_P(L)`, the base's mean size given
`|τ| ≥ L`); `D_{<L}` is `Nat.card` of the derivations of size below `L`. The first clause is about
the number `m_P(L)`; the frontier of the sweep is not compared with `L`. -/
theorem witness_tiedBranchGrammar_floor_log (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hba : b < a) (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P)
    (hPpos : tiedBranchGrammar.IsPositiveLaw P) (hPsub : tiedBranchGrammar.IsSubcriticalLaw P)
    (hA : ∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
    (Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0))
    (hPm : (Pm : Measure (tiedBranchGrammar.Derivation 0)) =
      tiedBranchGrammar.derivationMeasure P hPp 0) :
    (∀ c : ℝ, ∃ K : ℝ, ∀ N L : ℕ,
      (Nat.card {τ : tiedBranchGrammar.Derivation 0 // DerivationLaw.nodeCount τ < L} : ℝ) ≤
          c * N →
      lawMeanSize tiedBranchGrammar 0 (ProbabilityTheory.cond
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) {τ | L ≤ DerivationLaw.nodeCount τ}) ≤
          ENNReal.ofReal (K * (1 + Real.log N))) ∧
    ∀ δ : ℝ, 0 < δ → δ < 4 / 5 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∃ K : ℝ, ∀ R : RepeatMeasure (tiedBranchGrammar.Derivation 0),
          ∀ j : ℕ, ∃ i < N (j + 1),
            ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - K) ≤
              lawMeanSize tiedBranchGrammar 0
                (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N
                  (StageClock.stageOf N i)) := by
  exact (TiedBranchSize.small_floor_linear_size_witness ha0 ha1 hb0 hba hPp hPpos hPsub hA hB Pm
    hPm).imp_right fun h δ hδ hδ45 η hη N σ hN => (h δ hδ hδ45 η hη N σ hN).imp fun K hK R =>
      hK CappedRamp.RatioCap.size R

section StatementsV24

open scoped NNReal

/-- **E-V-24(m)(v), the cost at the budget itself.** Let a cyclic component be reachable from
`s`. At every repeat measure and every budget `0 < δ < 1`
the stage law in force at the draw of index `i` has expected size at least `sps_δ(√i/2) − D` for all
large `i`, `D` read from the base. At a repeat measure whose gradient bound is at most one the
expected size is `O(ln i)` if and only if `sps_δ(X)` is `O(ln X)`.

Reading: `sps_δ(X)` is `CappedRamp.spreadSize`; the gradient bound is `R.bound`; the rest as in
`size_sweep_size_spreadSize`. -/
theorem size_sweep_size_spreadSize_budget {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    (∃ D : ℕ, ∀ (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ), 0 < δ → δ < 1 → 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ᶠ i : ℕ in atTop,
        CappedRamp.spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount δ (√i / 2) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            R δ η N (StageClock.stageOf N i)) + D) ∧
    ∀ (R : RepeatMeasure (G.Derivation s)),
      (∀ {ι : Type} (F : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ 1) →
      ∀ (δ η : ℝ), 0 < δ → δ < 1 → 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ((∃ A : ℝ, ∀ᶠ i : ℕ in atTop,
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            R δ η N (StageClock.stageOf N i)) ≤ ENNReal.ofReal (A * Real.log i)) ↔
        ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → CappedRamp.spreadSize (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount δ X ≤ ENNReal.ofReal (a * Real.log X + b)) := by
  exact ⟨(Skeleton.ratioCap_stageLaws_size_ge_spreadSize_budget hG hPp hPpos hPsub Pm hPm hcyc).imp
      fun _ h => h CappedRamp.RatioCap.size,
    fun R hΛ _ _ hδ hδ1 hη _ _ hN => Skeleton.ratioCap_sweep_log_iff_spreadSize_le_log hG hPp hPpos
      hPsub Pm hPm hcyc CappedRamp.RatioCap.size R hΛ hδ hδ1 hη hN⟩

/-- **E-V-24(m)(v), witness: a budget at which the cost jumps** (V.24(m)(v)). There are a
productive grammar and safe rows such that at every repeat measure and on every clock, at the budget
one half, the expected size of the law in force at the draw of index `i` is at least `i^{1/10}/44`
for all large `i`, while at a gradient bound of at most one and every budget above one half it is
`O(ln i)`.

Reading: the grammar, whose rules `S` all reaches, is `S → x⟨S⟩ | ⟨A⟩ | ⟨B⟩ | c`, `A → a⟨A⟩ | d`,
`B → b₁⟨B⟩ | b₂⟨B⟩ | e` at the rows `(1/2, 1/6, 1/6, 1/6)`, `(1/2, 1/2)`, `(1/4, 1/4, 1/2)`. -/
theorem witness_spreadSizeJump_sweep_cost :
    ∃ (n : ℕ) (G : Skeleton (Fin n)) (s : Fin n) (P : G.ProdFun)
    (hPp : G.IsProperLaw P), G.Productive ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P ∧
    ∀ Pm : ProbabilityMeasure (G.Derivation s),
      (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s →
      ∀ (R : RepeatMeasure (G.Derivation s)) (η : ℝ), 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ i : ℕ in atTop, ENNReal.ofReal ((i : ℝ) ^ (1 / 10 : ℝ) / 44) ≤
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
          R (1 / 2) η N (StageClock.stageOf N i))) ∧
      ((∀ {ι : Type} (F : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ 1) →
        ∀ δ : ℝ, 1 / 2 < δ → δ < 1 → ∃ A : ℝ, ∀ᶠ i : ℕ in atTop,
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            R δ η N (StageClock.stageOf N i)) ≤ ENNReal.ofReal (A * Real.log i)) := by
  exact ⟨3, SpreadSizeJumpWitness.skeleton, 0, SpreadSizeJumpWitness.rows,
    SpreadSizeJumpWitness.isProperLaw_rows, SpreadSizeJumpWitness.skeleton_productive,
    SpreadSizeJumpWitness.isPositiveLaw_rows, SpreadSizeJumpWitness.isSubcriticalLaw_rows,
    fun _ hPm R _ hη _ _ hN => ⟨SpreadSizeJumpWitness.rpow_le_sweep_half hPm _ R hη hN,
      fun hΛ _ hδ hδ1 => SpreadSizeJumpWitness.sweep_log_of_half_lt hPm _ R hΛ hδ hδ1 hη hN⟩⟩

/-- **E-V-24(m)(v), witness: the gradient bound does not decide the order** (V.24(m)(v), V.36). For
every `Λ > 1` there are an admissible grammar, safe rows, a budget `δ` and two repeat measures with
gradient bound at most `Λ`, at one of which the expected size is `O(ln n)` and at the other at least
`c √i`.

Reading: the grammar is that of V.22, at `π_A = δ = 1/2` and `a = 1/2`; the two measures are the
exact one and the kept-draw measure at `Λ`. -/
theorem witness_tiedBranchGrammar_two_orders (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1)
    (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P)
    (R R' : RepeatMeasure (tiedBranchGrammar.Derivation 0)),
    tiedBranchGrammar.IsPositiveLaw P ∧ tiedBranchGrammar.IsSubcriticalLaw P ∧
    (∀ {ι : Type} (F : Occupancy.DrawFamily (tiedBranchGrammar.Derivation 0) ι) (m : ℕ),
      R.bound F m ≤ Λ ∧ R'.bound F m ≤ Λ) ∧
    ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
      (Pm : Measure (tiedBranchGrammar.Derivation 0)) =
        tiedBranchGrammar.derivationMeasure P hPp 0 →
      ∀ η : ℝ, 0 < η → ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        (∀ᶠ n : ℕ in atTop, ∀ i < n, lawMeanSize tiedBranchGrammar 0
          (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N
            (StageClock.stageOf N i)) ≤ ENNReal.ofReal (C₀ * Real.log n)) ∧
        ∀ᶠ i : ℕ in atTop, ENNReal.ofReal (c * √i) ≤ lawMeanSize tiedBranchGrammar 0
          (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R' δ η N
            (StageClock.stageOf N i)) := by
  obtain ⟨P, hPp, hPpos, hPsub, hS, hA, hB⟩ := TiedBranchSize.exists_tie_rows
    (πA := 1 / 2) (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1 / 2, by norm_num, by norm_num, P, hPp, Ramp.exactMeasure, Ramp.keptDrawMeasure Λ hΛ.le,
    hPpos, hPsub, fun F m => ⟨(Ramp.bound_exactMeasure F m).le.trans hΛ.le,
      (Ramp.bound_keptDrawMeasure hΛ.le F m).le⟩,
    fun Pm hPm η hη => (TiedBranchSize.tie_two_orders_at_one_bound CappedRamp.RatioCap.size
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPp hPpos hPsub hS hA hB hPm hΛ le_rfl
      (by norm_num) (by linarith) hη).2⟩

end StatementsV24

section StatementsV24B

open scoped NNReal

/-- **E-V-24(m)(v), the cost at every base** (V.24(m)(v), with V.D13(b), V.D15). Let a cyclic
component be reachable from `s`. For a share `h` and a real `X` let `sps_h(X)` be the least expected
size of a law of the size family of the base that puts mass at most `h` on its derivations of mass
above `1/X`. At every repeat measure, every budget `0 < δ < 1` and every `δ' > δ`, the stage law in
force at the draw of index `i` has expected size at least `sps_{δ'}((δ' − δ) i/(2δ'))` for all large
`i`. For the tolerance fixed there is one constant `C₀` such that at every repeat measure whose
gradient is bounded by `Λ`, every budget and every clock, the law of stage `j` has relative entropy
from the base and expected size at most `C₀ (1 + sps_h(N_{j+1}/(δ − h Λ)))` for every `h ≥ 0` with
`h Λ < δ`, and at most `C₀ (1 + sps_h(8 (N_{j+1}/δ)²))` for every `h ≥ 0` with `h Λ ≤ δ`, at a
budget `δ ≤ 1`.

Reading: `sps_h(X)` is `CappedRamp.spreadSize`, an infimum in `[0, ∞]`; a member of the size family
is `ClassInvariantLaw.IsMember`; the rest as in `size_sweep_cost_of_heavySpread`, except that
a reachable cyclic component is assumed here. -/
theorem size_sweep_size_spreadSize {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (η : ℝ) (hη : 0 < η) :
    (∀ (R : RepeatMeasure (G.Derivation s)) (δ δ' : ℝ), 0 < δ → δ < 1 → δ < δ' →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ᶠ i : ℕ in atTop,
        CappedRamp.spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount δ'
            ((δ' - δ) / (2 * δ') * i) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            R δ η N (StageClock.stageOf N i))) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : RepeatMeasure (G.Derivation s)) (Λ : ℝ),
      (∀ {ι : Type} (F : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ) →
      ∀ δ h : ℝ, 0 < δ → 0 ≤ h → h * Λ < δ →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + CappedRamp.spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (N (j + 1) / (δ - h * Λ))) ∧
        lawMeanSize G s
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N j) ≤
          ENNReal.ofReal C₀ * (1 + CappedRamp.spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (N (j + 1) / (δ - h * Λ)))) ∧
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : RepeatMeasure (G.Derivation s)) (Λ : ℝ),
      (∀ {ι : Type} (F : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ) →
      ∀ δ h : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ h → h * Λ ≤ δ →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + CappedRamp.spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (8 * (N (j + 1) / δ) ^ 2)) ∧
        lawMeanSize G s
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N j) ≤
          ENNReal.ofReal C₀ * (1 + CappedRamp.spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (8 * (N (j + 1) / δ) ^ 2)) := by
  exact ⟨fun R δ δ' hδ hδ1 hδδ N σ hN => Skeleton.ratioCap_stageLaws_size_ge_spreadSize hG hPp hPpos
      hPsub Pm hPm hcyc CappedRamp.RatioCap.size R hδ hδ1 hδδ hη hN,
    (Skeleton.ratioCap_stageLaws_size_le_spreadSize hG hPp hPpos hPsub Pm hPm hcyc hη).imp
      fun _ h => ⟨h.1, h.2 CappedRamp.RatioCap.size⟩,
    (Skeleton.ratioCap_stageLaws_size_le_spreadSize_edge hG hPp hPpos hPsub Pm hPm hcyc hη).imp
      fun _ h => ⟨h.1, h.2 CappedRamp.RatioCap.size⟩⟩

/-- **E-V-24(m)(v), logarithmic cost up to the budget** (V.24(m)(v)). Let `h ≥ 0` and let `a`, `b`
be such that for every `X ≥ 1` some length `n ≤ a ln X + b` with `p_n > 0` has its derivations of
mass above `p_n/X` carrying at most `h p_n`. At a repeat measure whose gradient is bounded by `Λ`,
at every budget `δ < 1` with `h Λ ≤ δ`, the relative entropy from the base and the expected length
of every stage law used up to `N` are `O(ln N)`, and the expected number of nodes generated through
`N` is `Θ(N ln N)` while `𝔼 U(N) ≥ (1 − δ)(N − Δ)/e`.

Reading: as `size_sweep_cost_of_heavySpread`; the heavy derivations may change with `X`, and
`h Λ = δ` is allowed. The strength is not bounded here. -/
theorem size_sweep_cost_of_heavyShare {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (Λ : ℝ)
    (hΛ : ∀ {ι : Type} (F : Occupancy.DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    (h : ℝ) (hh : 0 ≤ h)
    (hsp : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n ∧
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) <
            ENNReal.ofReal X * (Pm : Measure (G.Derivation s)) {τ}} ≤
        ENNReal.ofReal h * (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hhΛ : h * Λ ≤ δ) (η : ℝ) (hη : 0 < η) :
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤ ENNReal.ofReal (C * Real.log n) ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            R δ η N (StageClock.stageOf N i)) ≤ ENNReal.ofReal (C * Real.log n)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (nodesUpto G s n ω) ∂StageClock.sweepMeasure N
              (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N
          (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount R δ η N) := by
  exact Skeleton.ratioCap_sweep_cost_of_heavyShare hG hPp hPpos hPsub Pm hPm
    CappedRamp.RatioCap.size R hΛ hδ hδ1 hh hhΛ hη hsp

/-- **E-V-24(m)(v), a logarithmic cost reads back** (V.24(m)(v)). Let a cyclic component be
reachable from `s`. If at one repeat measure, one budget `0 < δ < 1` and on one clock the expected
length of the stage law in force at the draw of index `i` is at most `A ln i` for all large `i`,
then at every `δ' > δ` there are `a`, `b` with `sps_{δ'}(X) ≤ a ln X + b` for every `X ≥ 1`.

Reading: as `size_sweep_size_spreadSize`. -/
theorem size_sweep_spreadSize_le_log {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (R : RepeatMeasure (G.Derivation s))
    (δ δ' : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδδ : δ < δ') (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : StageClock.IsSlackCheckpoints N σ) (A : ℝ)
    (hlog : ∀ᶠ i : ℕ in atTop, lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
      DerivationLaw.nodeCount R δ η N (StageClock.stageOf N i)) ≤
        ENNReal.ofReal (A * Real.log i)) :
    ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → CappedRamp.spreadSize (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount δ' X ≤ ENNReal.ofReal (a * Real.log X + b) := by
  exact Skeleton.spreadSize_le_log_of_eventually hG hPp hPpos hPsub Pm hPm hcyc
    CappedRamp.RatioCap.size R hδ hδ1 hδδ hη hN hlog

/-- **E-V-24(m)(vi), the collision measure** (V.24(m)(vi), with V.D13(a)). Let a cyclic component be
reachable from `s`, and let `sps^coll(X)` be the
least expected size of a law `Q` of the size family of the base with `⟨Q, Q⟩ ≤ 1/X`. For the
tolerance fixed there is one constant `C₀` such that at every budget `0 < δ ≤ 1`, on every clock and
at every stage `j`, the stage law at the collision measure has expected size at least
`sps^coll(N_{j+1}/(16δ))` and at most `C₀ (1 + sps^coll(5 N_{j+1}/δ²))`, and relative entropy from
the base at most the latter.

Reading: `sps^coll(X)` is `CappedRamp.collisionSize`; as in `size_sweep_size_spreadSize`. -/
theorem size_sweep_size_collisionSize {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (η : ℝ) (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        CappedRamp.collisionSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount
            (N (j + 1) / (16 * δ)) ≤
          lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            Ramp.collisionMeasure δ η N j) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
              Ramp.collisionMeasure δ η N j : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + CappedRamp.collisionSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount (5 * N (j + 1) / δ ^ 2)) ∧
        lawMeanSize G s (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount
            Ramp.collisionMeasure δ η N j) ≤
          ENNReal.ofReal C₀ * (1 + CappedRamp.collisionSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount (5 * N (j + 1) / δ ^ 2)) := by
  exact (Skeleton.ratioCap_stageLaws_collision_size hG hPp hPpos hPsub Pm hPm hcyc hη).imp
    fun _ h => ⟨h.1, h.2 CappedRamp.RatioCap.size⟩

end StatementsV24B

open scoped NNReal in
open Occupancy Ramp DerivationLaw ClassInvariantLaw in
/-- **E-V-24(l), witness: at the flat base a stage's factor can fall in the size.** (V.24(l)) On the
three-size grammar with `10⁶` derivations of size `1`, three of size `2` and `13·10⁶` of size
`k + 3`, `k ≥ 10⁶`, from the flat base, under the exact measure, with the budget `10⁻⁶`, the
geometric clock from `1`, any ratio cap and every tolerance `η ≥ 0`: stage `2` has a positive finite
strength and a frontier beyond `2`, and its factor `Q(τ)/P(τ)` is strictly smaller at size `2` than
at size `1`. -/
theorem witness_threeSizesGrammar_factor_falls {K L k : ℕ} [NeZero L]
    (hK : K = 10 ^ 6) (hL : L = 13 * 10 ^ 6)
    (hk : 10 ^ 6 ≤ k) :
    (threeSizesGrammar K 3 L k).Productive ∧ (threeSizesGrammar K 3 L k).IsPreconditioned 0 ∧
    {τ : (threeSizesGrammar K 3 L k).Derivation 0 | nodeCount τ = 1}.ncard = K ∧
    {τ : (threeSizesGrammar K 3 L k).Derivation 0 | nodeCount τ = 2}.ncard = 3 ∧
    {τ : (threeSizesGrammar K 3 L k).Derivation 0 | nodeCount τ = k + 3}.ncard = L ∧
    ∀ P : (threeSizesGrammar K 3 L k).ProdFun,
      P = (threeSizesGrammar K 3 L k).chart (threeSizesGrammar K 3 L k).unitCharge
        ((threeSizesGrammar K 3 L k).boltzmannShares 0) →
      ∃ hPp : (threeSizesGrammar K 3 L k).IsProperLaw P,
        (threeSizesGrammar K 3 L k).IsPositiveLaw P ∧ (threeSizesGrammar K 3 L k).IsSubcriticalLaw
        P ∧
        ∀ Pm : ProbabilityMeasure ((threeSizesGrammar K 3 L k).Derivation 0),
          (Pm : Measure ((threeSizesGrammar K 3 L k).Derivation 0)) =
            (threeSizesGrammar K 3 L k).derivationMeasure P hPp 0 →
          ∀ (C : CappedRamp.RatioCap.{0} ((threeSizesGrammar K 3 L k).Derivation 0)) (η : ℝ), 0 ≤ η
          →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N law 2 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N law 2 ≠ ⊤ ∧
          2 < CappedRamp.stageFrontier C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N law 2 ∧
          ∀ τ τ' : (threeSizesGrammar K 3 L k).Derivation 0, nodeCount τ = 1 → nodeCount τ' = 2 →
            (law 2 : Measure ((threeSizesGrammar K 3 L k).Derivation 0)) {τ'} /
                (Pm : Measure ((threeSizesGrammar K 3 L k).Derivation 0)) {τ'} <
              (law 2 : Measure ((threeSizesGrammar K 3 L k).Derivation 0)) {τ} /
                (Pm : Measure ((threeSizesGrammar K 3 L k).Derivation 0)) {τ} := by
  exact PricedGrammars.ThreeSizesFactorFallWitness.factor_size_two_lt_factor_size_one hK hL hk

end GapCriterion

/-! ### V.36′ — the sharp threshold at the exact tie -/

section SharpThreshold

/-- **E-V-36′, the sharp threshold: linear below `π_A` at the exact measure** (V.36′, with V.22,
V.D13(c)). On V.22's grammar at `a = b`, with start row `(π_A, π_B)`: at the exact measure,
for every budget `δ < π_A` the stage law at count `N` has expected size at least `c(δ, π_A)·N`
for all large `N` (linear cost: `A`'s one derivation per size takes the share `π_A` of every
length, so a draw landing on it repeats unless the sizes are spread over about `N` values).

Reading: the skeleton and the base are `witness_tiedBranchGrammar_tie_heavyMass_ge`'s
(`tiedBranchGrammar`, rows `(π_A, 1 − π_A)` at `S`, `(a, 1 − a)` at `A`, `(a/2, a/2, (1 − a)/3 ×3)`
at `B`, every `π_A, a ∈ (0, 1)`); the exact measure is `exactR tiedBranchGrammar 0`; the sweep is
the one at the length-bound cap (`CappedRamp.stageLaws RatioCap.size`, `η > 0` the transition
parameter, any clock with slack); "the stage law at count `N`" is the law in force at the draw of
index `n` (`StageClock.stageOf N n`), as `ratioCap_sweep_log_lower` reads it; "`c(δ, π_A)`" is read
thus: `c > 0` chosen after `π_A` and `δ` and before the rows' `a`, `η` and the clock; "for all large
`N`" is `∀ᶠ n in atTop`, its threshold free to depend on everything. The parenthesis after the claim
is the route of the proof. `0 < δ` is the budget's standing range. -/
theorem witness_tiedBranchGrammar_tie_sweep_linear :
    ∀ πA δ : ℝ, 0 < πA → πA < 1 → 0 < δ → δ < πA → ∃ c : ℝ, 0 < c ∧
      ∀ a : ℝ, 0 < a → a < 1 →
      ∀ (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P),
        tiedBranchGrammar.IsPositiveLaw P → tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) = tiedBranchGrammar.derivationMeasure P hPp
            0 →
      ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * n) ≤
          lawMeanSize tiedBranchGrammar 0
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount (exactR tiedBranchGrammar 0) δ η N
              (StageClock.stageOf N n)) := by
  intro πA δ hπ0 hπ1 hδ hδπ
  obtain ⟨c, hc, h⟩ := TiedBranchSize.tie_sweep_linear πA δ hπ0 hπ1 hδ hδπ
  exact ⟨c, hc, h CappedRamp.RatioCap.size (exactR tiedBranchGrammar 0)⟩

/-- **E-V-36′, the sharp threshold: logarithmic from `π_A` on at the exact measure** (V.36′, with
V.22, V.24(e), V.D13(c)). On V.22's grammar at `a = b`, with start row `(π_A, π_B)`: at the exact
measure, for every `δ ≥ π_A` the stage laws' expected sizes are `O(ln N)` (logarithmic cost).

Reading: as `witness_tiedBranchGrammar_tie_sweep_linear`; "`O(ln N)`" as in
`size_orderOneGap_sweep_log_upper`: one `C > 0`, chosen after the base, `δ` and `η` and before the
clock, such that for every clock with slack, for all large counts `n`, every stage law used up to
`n` has expected size (`lawMeanSize`) at most `C ln n`. No upper bound on `δ` is
assumed. -/
theorem witness_tiedBranchGrammar_tie_sweep_exact_log :
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P),
        tiedBranchGrammar.IsPositiveLaw P → tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) = tiedBranchGrammar.derivationMeasure P hPp
            0 →
      ∀ δ : ℝ, πA ≤ δ → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∀ᶠ n : ℕ in atTop, ∀ i < n,
          lawMeanSize tiedBranchGrammar 0
              (CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm DerivationLaw.nodeCount (exactR tiedBranchGrammar 0) δ η N
                (StageClock.stageOf N i)) ≤
            ENNReal.ofReal (C * Real.log n) := by
  exact TiedBranchSize.tie_sweep_exact_log_of_le

/-- **E-V-36′, the threshold is absent at the collision measure** (V.36′, with V.22, V.D13(b)). On
V.22's grammar at `a = b`, with start row `(π_A, π_B)`: at the collision measure the
cost is linear at every budget: the collision reading of `A`'s draws alone is at least
`N π_A²/(2·#lengths)`, so the stage law at count `N` has expected size at least
`c′·π_A² N/δ`.

Reading: the skeleton, the base and the sweep as in `witness_tiedBranchGrammar_tie_sweep_linear`, at
the repeat measure `Ramp.collisionMeasure` on `Der(S)`; "the stage law at count `N`" is read as in
`witness_tiedBranchGrammar_tie_lawMeanSize_linear` (stage `j`'s law, computed at `N = N_{j+1}`,
every `j`); `c′` is one absolute constant, chosen before everything; "at every budget" is every
`δ > 0`. The middle sentence (the collision reading of `A`'s draws) is the route of the proof and is
not stated. -/
theorem witness_tiedBranchGrammar_tie_sweep_collision :
    ∃ c' : ℝ, 0 < c' ∧
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : tiedBranchGrammar.ProdFun) (hPp : tiedBranchGrammar.IsProperLaw P),
        tiedBranchGrammar.IsPositiveLaw P → tiedBranchGrammar.IsSubcriticalLaw P →
        (∀ e : tiedBranchGrammar.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0),
        (Pm : Measure (tiedBranchGrammar.Derivation 0)) = tiedBranchGrammar.derivationMeasure P hPp
            0 →
      ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∀ j : ℕ, ENNReal.ofReal (c' * πA ^ 2 * N (j + 1) / δ) ≤
          lawMeanSize tiedBranchGrammar 0
            (CappedRamp.stageLaws CappedRamp.RatioCap.size
                Pm DerivationLaw.nodeCount
                (Ramp.collisionMeasure :
                  RepeatMeasure (tiedBranchGrammar.Derivation 0)) δ η N j) := by
  obtain ⟨c', hc', h⟩ := TiedBranchSize.tie_sweep_collision
  exact ⟨c', hc', h CappedRamp.RatioCap.size⟩

open scoped NNReal in
/-- **E-V-36, the number of nodes at every budget from `π_A` on** (V.36). On V.22's grammar at
`a = b`, with start row `(π_A, π_B)`, at the exact measure and every budget `δ` in `[π_A, 1)`: the
expected number of nodes generated through draw `n` lies between `c n ln n` and `C₀ n ln n` for all
large `n`, with constants chosen before the clock.

Reading: the run is `sweepMeasure` of the stage laws; the rest as in
`witness_tiedBranchGrammar_tie_sweep_exact_log`. -/
theorem witness_tiedBranchGrammar_tie_nodes {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a)
    (ha1 : a < 1) {P : tiedBranchGrammar.ProdFun} (hPp : tiedBranchGrammar.IsProperLaw P)
    (hPpos : tiedBranchGrammar.IsPositiveLaw P) (hPsub : tiedBranchGrammar.IsSubcriticalLaw P)
    (hS : ∀ e : tiedBranchGrammar.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : tiedBranchGrammar.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : tiedBranchGrammar.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (tiedBranchGrammar.Derivation 0))
    (hPm : (Pm : Measure (tiedBranchGrammar.Derivation 0)) =
      tiedBranchGrammar.derivationMeasure P hPp 0)
    {δ : ℝ} (hδ : πA ≤ δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n, (DerivationLaw.nodeCount (ω i) : ℝ))
            ∂StageClock.sweepMeasure N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount Ramp.exactMeasure δ η N) ∧
        ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n, (DerivationLaw.nodeCount (ω i) : ℝ))
            ∂StageClock.sweepMeasure N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount Ramp.exactMeasure δ η N) ≤
          ENNReal.ofReal (C₀ * n * Real.log n) := by
  exact (TiedBranchSize.tie_sweep_log_of_le CappedRamp.RatioCap.size Ramp.exactMeasure
    (fun F m => (Ramp.bound_exactMeasure F m).le) hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
    hδ hδ1 hη).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, fun N σ hN =>
      (h.2.2 N σ hN).mono fun _ h => h.2.2⟩

end SharpThreshold

/-! ### V.43′ — W-V.43: a forced law need not keep the base's exponent -/

section ForcedExponentWitness

/-- **Witness skeleton W-V.43** (local to this file): rules `S = 0`, `A = 1`, `T = 2`; `S → ⟨S⟩⟨A⟩
| b`,
`A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`, `T → t` (productions numbered in the order written; terminals are not
modelled). Cyclic components `{S}` and `{A}`; `S` reaches `A`, `A` reaches `T`. -/
abbrev forcedExponentGrammar : Skeleton (Fin 3) where
  Production R := Fin (![2, 3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ (S = 0 ∨ S = 1)) ∨ (R = 1 ∧ p.val ≤ 1 ∧ S = 1) ∨
      (R = 1 ∧ p.val = 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The setting of W-V.43 at minimum `L`** (built here from the library `Laps.DecoratedSkeleton`):
minimum `L` on the component containing `A = 1`, `0` on every other component, width one everywhere,
switch off. -/
def forcedExponentSetting (L : ℕ) : Laps.DecoratedSkeleton forcedExponentGrammar :=
  ⟨fun C => if (1 : Fin 3) ∈ C.1 then L else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

/-- **E-V-43′, witness W-V.43: forcing multiplies the powered sum at the entry** (V.43′, with V.D20,
II.D7). On `S → ⟨S⟩⟨A⟩ | b` at `S`'s row `(1/2, 1/2)`,
`A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a` at `(3/10, 3/10, 2/5)`, `T → t` (pricing outputs, I.21): forcing `A` to
minimum `L` at width one multiplies the powered sum at the entry into `A` by `r(β)^L`,
`r(β) = (s_1^β + s_2^β)/(s_1 + s_2)^β > 1` for `β < 1`.

Reading: the skeleton is `forcedExponentGrammar`; the rows `P` are the stated ones (proper, strictly
positive and subcritical, so the output of a pricing, I.21; the statement reads the rows);
`s_1 = s_2 = 3/10` are `A`'s two stays; "forcing `A` to minimum `L` at width one" is the setting
`forcedExponentSetting L` and its forced law (V.D20) `Laps.DecoratedSkeleton.forcedLaw`; "the
powered sum at the entry into `A`" is read at a derivation started at `A` (an entry draws its count
`ℓ = L`): the forced law's powered sum `Σ_τ μ{τ}^β` over `Der(A)` against the base's
`G.poweredSum P β A` (II.D7); the identity is stated at every real order `β` and every `L` (at
`β ≤ 0` both sides read `⊤` in `ℝ≥0∞`: `Der(A)` is infinite and every term is at least `1`, the
forced law's zero masses included, and `r(β)^L > 0`); "`r(β) > 1` for `β < 1`" at every real
`β < 1`. -/
theorem witness_forcedExponentGrammar_forced_powered (P : forcedExponentGrammar.ProdFun) (hPp :
    forcedExponentGrammar.IsProperLaw P)
    (hS : ∀ e : forcedExponentGrammar.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : forcedExponentGrammar.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : forcedExponentGrammar.Production 2, P 2 e = 1) :
    (∀ (L : ℕ) (β : ℝ),
      ∑' τ : forcedExponentGrammar.Derivation 1,
          (forcedExponentSetting L).forcedLaw P hPp 1 {τ} ^ β =
        ENNReal.ofReal ((((3 / 10 : ℝ) ^ β + (3 / 10 : ℝ) ^ β) /
            ((3 / 10 : ℝ) + 3 / 10) ^ β) ^ L) *
          forcedExponentGrammar.poweredSum P β 1) ∧
    ∀ β : ℝ, β < 1 →
      1 < ((3 / 10 : ℝ) ^ β + (3 / 10 : ℝ) ^ β) / ((3 / 10 : ℝ) + 3 / 10) ^ β := by
  exact ForcedExponentWitness.forced_powered P hPp hS hA hT

/-- **E-V-43′, witness W-V.43: the forced law's exponent exceeds the base's** (V.43′, with V.D20,
II.D8). On W-V.43's grammar and rows, the stage law's exponent rises from the
base's (`0.8294…`) at `L = 1`: a stage law of Laps sampled on its own need not keep the base's
discovery exponent.

Reading: as `witness_forcedExponentGrammar_forced_powered`, from the start `S = 0`; "the stage law"
is the forced law of the setting at `L = 1` (`forcedExponentSetting 1`); the exponent of a law is
the law-level critical order `StageClock.lawCriticalOrder` (the infimum of the orders with a finite
powered sum of the point masses), which at the base law is the rows' critical order
(`lawCriticalOrder_derivationMeasure`), the discovery exponent under a cyclic reach
(`BatchCollision.criticalOrder_eq_discoveryExponent`). The values `0.8294…` and `0.8508…` are
`witness_forcedExponentGrammar_lawCriticalOrder_values`, and the limit `1` as `L` grows is
`witness_forcedExponentGrammar_tendsto_lawCriticalOrder`. -/
theorem witness_forcedExponentGrammar_lawCriticalOrder_lt (P : forcedExponentGrammar.ProdFun)
    (hPp : forcedExponentGrammar.IsProperLaw P)
    (hS : ∀ e : forcedExponentGrammar.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : forcedExponentGrammar.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : forcedExponentGrammar.Production 2, P 2 e = 1) :
    StageClock.lawCriticalOrder (forcedExponentGrammar.derivationMeasure P hPp 0) <
      StageClock.lawCriticalOrder ((forcedExponentSetting 1).forcedLaw P hPp 0) := by
  exact ForcedExponentWitness.forced_exponent P hPp hS hA hT

/-- **E-V-43′, witness W-V.43: the exponent tends to one** (V.43′, with V.D20). On W-V.43's grammar
and rows, the stage law's exponent tends to `1` as the minimum `L` forced on `A` grows.

Reading: as `witness_forcedExponentGrammar_lawCriticalOrder_lt`: the stage law at minimum `L` is the
forced law of `forcedExponentSetting L` from the start `S = 0`, its exponent the law-level critical
order `StageClock.lawCriticalOrder` (in `EReal`); "tends to `1` as `L` grows" is the limit `1` along
`L → ∞` (monotonicity in `L` is not stated). That the search of Laps chooses such settings is not
claimed. -/
theorem witness_forcedExponentGrammar_tendsto_lawCriticalOrder (P : forcedExponentGrammar.ProdFun)
    (hPp : forcedExponentGrammar.IsProperLaw P)
    (hS : ∀ e : forcedExponentGrammar.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : forcedExponentGrammar.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : forcedExponentGrammar.Production 2, P 2 e = 1) :
    Tendsto (fun L : ℕ =>
        StageClock.lawCriticalOrder ((forcedExponentSetting L).forcedLaw P hPp 0))
      atTop (𝓝 (1 : EReal)) := by
  exact ForcedExponentWitness.forced_limit P hPp hS hA hT

/-- **E-V-43′, witness W-V.43: the two exponents' values** (V.43′, with V.D20, II.D8). On W-V.43's
grammar and rows the base's exponent is `0.8294…` and the stage law's at
`L = 1` is `0.8508…`.

Reading: as `witness_forcedExponentGrammar_lawCriticalOrder_lt` (the exponents are law-level
critical orders, in `EReal`); a decimal written `0.8294…` is its truncation interval `[0.8294,
0.8295)`, and `0.8508…` is `[0.8508, 0.8509)`, the endpoints written as `k / 10000`. -/
theorem witness_forcedExponentGrammar_lawCriticalOrder_values (P : forcedExponentGrammar.ProdFun)
    (hPp : forcedExponentGrammar.IsProperLaw P)
    (hS : ∀ e : forcedExponentGrammar.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : forcedExponentGrammar.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : forcedExponentGrammar.Production 2, P 2 e = 1) :
    (((8294 / 10000 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder (forcedExponentGrammar.derivationMeasure P hPp 0) ∧
      StageClock.lawCriticalOrder (forcedExponentGrammar.derivationMeasure P hPp 0) <
        ((8295 / 10000 : ℝ) : EReal)) ∧
    (((8508 / 10000 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder ((forcedExponentSetting 1).forcedLaw P hPp 0) ∧
      StageClock.lawCriticalOrder ((forcedExponentSetting 1).forcedLaw P hPp 0) <
        ((8509 / 10000 : ℝ) : EReal)) := by
  exact ForcedExponentWitness.forced_values P hPp hS hA hT

/-- **Witness skeleton of V.43, the fall** (local to this file): rules `S = 0`, `A = 1`, `B = 2`;
`S → ⟨S⟩⟨A⟩ | b`, `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` (productions `0`, `1` in the order written). Cyclic
components `{S}` and `{A, B}`. -/
abbrev exponentFallGrammar : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ (S = 0 ∨ S = 1)) ∨ (R = 1 ∧ p.val = 0 ∧ S = 2) ∨
      (R = 2 ∧ p.val = 0 ∧ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **E-V-43′, witness: forcing can lower the exponent** (V.43′, with V.D20, II.D8). On
`S → ⟨S⟩⟨A⟩ | b` and `A → a⟨B⟩ | x` at `(½, ½)`, `B → b⟨A⟩ | y` at `(0.1, 0.9)`, the stage law at
`L = 1` on `{A, B}` has exponent between `0.53` and `0.54`, strictly below the base's, which is
between `0.60` and `0.61`.

Reading: the skeleton is `exponentFallGrammar`, from the start `S = 0`; the setting has minimum one
on the component containing `A`, `0` on the other, width one, switch off; the exponent of a law is
the law-level critical order `StageClock.lawCriticalOrder`, as in
`witness_forcedExponentGrammar_lawCriticalOrder_lt`. -/
theorem witness_exponentFallGrammar_lawCriticalOrder_lt (P : exponentFallGrammar.ProdFun)
    (hPp : exponentFallGrammar.IsProperLaw P)
    (hS : ∀ e : exponentFallGrammar.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : exponentFallGrammar.Production 1, P 1 e = 1 / 2)
    (hB : ∀ e : exponentFallGrammar.Production 2, P 2 e = if e.val = 0 then 1 / 10 else 9 / 10) :
    let σ : Laps.DecoratedSkeleton exponentFallGrammar :=
      ⟨fun C => if (1 : Fin 3) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩
    StageClock.lawCriticalOrder (σ.forcedLaw P hPp 0) <
        StageClock.lawCriticalOrder (exponentFallGrammar.derivationMeasure P hPp 0) ∧
      (((60 / 100 : ℝ) : EReal) ≤
          StageClock.lawCriticalOrder (exponentFallGrammar.derivationMeasure P hPp 0) ∧
        StageClock.lawCriticalOrder (exponentFallGrammar.derivationMeasure P hPp 0) ≤
          ((61 / 100 : ℝ) : EReal)) ∧
      (((53 / 100 : ℝ) : EReal) ≤ StageClock.lawCriticalOrder (σ.forcedLaw P hPp 0) ∧
        StageClock.lawCriticalOrder (σ.forcedLaw P hPp 0) ≤ ((54 / 100 : ℝ) : EReal)) := by
  exact ForcedExponentFallWitness.exponent_fall_witness P hPp hS hA hB

end ForcedExponentWitness

/-! ### V.43″ — W-V.43′: the pass-loop clause is needed -/

section PassLoopWitness

/-- **Witness skeleton W-V.43′** (local to this file): rules `X = 0`, `Y = 1`; `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`,
`Y → ⟨X⟩ | e` (productions numbered in the order written; terminals are not modelled). One cyclic
component `{X, Y}`; `X` is exit-free, `Y` is its exit rule. -/
abbrev passLoopGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (R = 0 ∧ p.val = 0) ∨ (R = 0 ∧ p.val = 1 ∧ S = 1) ∨
      (R = 1 ∧ p.val = 0 ∧ S = 0) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The setting of W-V.43′ at minimum `L`** (built here from the library
`Laps.DecoratedSkeleton`): minimum `L` on the component containing `X = 0` (the one cyclic
component), width one, switch off. -/
def passLoopSetting (L : ℕ) : Laps.DecoratedSkeleton passLoopGrammar :=
  ⟨fun C => if (0 : Fin 2) ∈ C.1 then L else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

/-- **E-V-43″, witness W-V.43′: one entry can raise the exponent** (V.43″, W-V.43′, with V.D20,
II.D8). On `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩` at `X`'s row `(3/10, 7/10)`, `Y → ⟨X⟩ | e` at
`(1/2, 1/2)` (pricing outputs, I.21), forcing the component to minimum `L` at width one gives a
stage law whose exponent is above the base's for every large enough `L`.

Reading: the skeleton is `passLoopGrammar`, the start `X = 0`; the rows `P` are the stated ones
(proper, strictly positive and subcritical, so the output of a pricing, I.21; the statement reads
the rows); "forcing the component to minimum `L` at width one" is `passLoopSetting L` and its forced
law `Laps.DecoratedSkeleton.forcedLaw`; the exponents are law-level critical orders
`StageClock.lawCriticalOrder` (in `EReal`); "for every large enough `L`" is `∃ L₀, ∀ L ≥ L₀`. -/
theorem witness_passLoopGrammar_lawCriticalOrder_lt (P : passLoopGrammar.ProdFun) (hPp :
    passLoopGrammar.IsProperLaw P)
    (hX : ∀ e : passLoopGrammar.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : passLoopGrammar.Production 1, P 1 e = 1 / 2) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      StageClock.lawCriticalOrder (passLoopGrammar.derivationMeasure P hPp 0) <
        StageClock.lawCriticalOrder ((passLoopSetting L).forcedLaw P hPp 0) := by
  exact PassLoopWitness.forced_exponent P hPp hX hY

/-- **E-V-43″, witness W-V.43′: the exponent tends to one** (V.43″, W-V.43′, with V.D20). On
W-V.43′'s grammar and rows the stage law's exponent tends to `1` as the minimum
`L` grows.

Reading: as `witness_passLoopGrammar_lawCriticalOrder_lt`; "tends to `1` as `L` grows" is the limit
`1` along `L → ∞`. -/
theorem witness_passLoopGrammar_tendsto_lawCriticalOrder (P : passLoopGrammar.ProdFun) (hPp :
    passLoopGrammar.IsProperLaw P)
    (hX : ∀ e : passLoopGrammar.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : passLoopGrammar.Production 1, P 1 e = 1 / 2) :
    Tendsto (fun L : ℕ =>
        StageClock.lawCriticalOrder ((passLoopSetting L).forcedLaw P hPp 0))
      atTop (𝓝 (1 : EReal)) := by
  exact PassLoopWitness.forced_limit P hPp hX hY

/-- **E-V-43″, witness W-V.43′: the base's exponent** (V.43″, W-V.43′, with II.D8). On W-V.43′'s
grammar and rows the base's exponent is `0.9692…`.

Reading: as `witness_passLoopGrammar_lawCriticalOrder_lt` (the exponent a law-level critical order,
in `EReal`); the decimal `0.9692…` is its truncation interval `[0.9692, 0.9693)`, the endpoints
written as `k / 10000`. -/
theorem witness_passLoopGrammar_lawCriticalOrder_base_value (P : passLoopGrammar.ProdFun)
    (hPp : passLoopGrammar.IsProperLaw P)
    (hX : ∀ e : passLoopGrammar.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : passLoopGrammar.Production 1, P 1 e = 1 / 2) :
    ((9692 / 10000 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder (passLoopGrammar.derivationMeasure P hPp 0) ∧
      StageClock.lawCriticalOrder (passLoopGrammar.derivationMeasure P hPp 0) <
        ((9693 / 10000 : ℝ) : EReal) := by
  exact PassLoopWitness.base_value P hPp hX hY

/-- **E-V-43″, witness W-V.43′: the grammar breaks the pass-loop clause only** (V.43″, W-V.43′, with
V.D20). One cyclic component `{X, Y}`, entered once, from the start
`X`; `X` is exit-free and its branching production lies on the exit-free cycle through `X`, so
every pass hands a fresh count to a new reference and the forced-stay count per derivation is
unbounded.

Reading: the cyclic components are `Condensation.cycComponents`; "entered once" is the entry count
`Skeleton.entryCount` summed over the component, `1` on every derivation from `X` (so
`EntriesAtMost` holds with `K = 1`); "lies on the exit-free cycle" is the failure of
`NoFreshOnPassLoop` at the component; "the forced-stay count is unbounded" is read at every minimum
`L ≥ 2` (the largest count `L + 1 − 1` at least `2`, where the pass-loop clause is asked): no `R` is
a forced-stay bound (`IsForcedStayBound`) of `passLoopSetting L` at the stated rows. -/
theorem witness_passLoopGrammar_not_noFreshOnPassLoop (P : passLoopGrammar.ProdFun)
    (hX : ∀ e : passLoopGrammar.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : passLoopGrammar.Production 1, P 1 e = 1 / 2) :
    Condensation.cycComponents passLoopGrammar = {{0, 1}} ∧
    (∀ τ : passLoopGrammar.Derivation 0,
      ∑ T ∈ ({0, 1} : Finset (Fin 2)), passLoopGrammar.entryCount {0, 1} T τ = 1) ∧
    Laps.IsExitFree passLoopGrammar 0 ∧
    (∀ C : passLoopGrammar.CycComponent, ¬ NoFreshOnPassLoop passLoopGrammar C) ∧
    ∀ L : ℕ, 2 ≤ L → ∀ R : passLoopGrammar.CycComponent → ℕ,
      ¬ IsForcedStayBound (passLoopSetting L) P R := by
  exact PassLoopWitness.pass_loop P hX hY

end PassLoopWitness

/-! ### Supporting mathematics (V.M1–V.M4) -/

/-- **E-V-M1** (V.M1, the second Bonferroni inequality at equal numbers). For `a ∈ [0, 1]` and
every count `n ≥ 0`, `(1 − a)^n ≤ 1 − n a + C(n, 2) a²`.

Reading: `a` is `q` and `n` is `m`; `C(n, 2)` is `m.choose 2`, cast into the ring.

Widened: `q` lies in any ordered commutative ring `R` (`CommRing`, a partial order and
`IsOrderedRing`), not only in the reals. -/
theorem one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    (1 - q) ^ m ≤ 1 - m * q + (m.choose 2 : R) * q ^ 2 := by
  exact _root_.one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq hq0 hq1 m

/-- **E-V-M2** (V.M2, the log-sum inequality). Let `x_i, y_i ∈ [0, ∞)` on a countable index set
have finite sums `Σ_i x_i` and `Σ_i y_i`; a term `0 · ln(0/y)` reads `0`, and `x ln(x/0)` reads `∞`
for `x > 0`. Every term `x_i ln(x_i/y_i)` is at least `x_i − y_i`, so `Σ_i x_i ln(x_i/y_i)` has a
value in `(−∞, ∞]`, and `Σ_i x_i ln(x_i/y_i) ≥ (Σ_i x_i) ln(Σ_i x_i / Σ_i y_i)`.

Reading: the tables are `x y : ι → ℝ`, nonnegative; "finite sums" is `Summable`; the term
`x ln(x/y)` with the two conventions is `InformationTheory.logSumTerm x y`, valued in the extended
reals `EReal` (`0` at `x = 0`, `⊤` at `x > 0 = y`, the real `x ln(x/y)` otherwise); "has a value in
`(−∞, ∞]`" is a sum `S : EReal` of the terms (`HasSum`) with `S ≥ Σ x − Σ y`, a real number, so
`S ≠ ⊥`; the right side `(Σ x) ln(Σ x / Σ y)` is `logSumTerm` at the two totals, read with the same
conventions.

Widened: the index type `ι` is any type, not only a countable one. -/
theorem log_sum_inequality {ι : Type*} {x y : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hy0 : ∀ i, 0 ≤ y i) (hx : Summable x) (hy : Summable y) :
    (∀ i, ((x i - y i : ℝ) : EReal) ≤ InformationTheory.logSumTerm (x i) (y i)) ∧
      ∃ S : EReal, HasSum (fun i => InformationTheory.logSumTerm (x i) (y i)) S ∧
        ((∑' i, x i - ∑' i, y i : ℝ) : EReal) ≤ S ∧
        InformationTheory.logSumTerm (∑' i, x i) (∑' i, y i) ≤ S := by
  exact InformationTheory.log_sum_inequality hx0 hy0 hx hy

/-- **E-V-M3, the relative entropy read at two laws** (V.M3, Pinsker's inequality: `KL(P ‖ P′)`).
Let `P` and `P′` be laws on a countable set and `KL(P ‖ P′) ∈ [0, ∞]` their relative entropy
(II.D14's divergence, read at any two laws on a countable set).

Reading: the countable set is `T` with measurable points; `P`, `P′` are probability measures;
`KL(P ‖ P′)` is `InformationTheory.discreteRelEntropy P P'`, defined as the sum in `[0, ∞]` of the
nonnegative integrand `P{τ} ln(P{τ}/P′{τ}) − P{τ} + P′{τ}` (`InformationTheory.discDiv`); the
statement says that it is the sum `Σ_τ P{τ} ln(P{τ}/P′{τ})` itself: the terms, with
`0 · ln(0/y) = 0` and `x ln(x/0) = ∞` for `x > 0` (`InformationTheory.logSumTerm`), sum in `EReal`
to `KL(P ‖ P′)`, `⊤` included. -/
theorem hasSum_logSumTerm_discreteRelEntropy {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P P' : Measure T) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] :
    HasSum (fun τ => InformationTheory.logSumTerm (P {τ}).toReal (P' {τ}).toReal)
      (InformationTheory.discreteRelEntropy P P' : EReal) := by
  exact InformationTheory.hasSum_logSumTerm_discreteRelEntropy P P'

/-- **E-V-M3, the inequality** (V.M3, Pinsker's inequality). Let `P` and `P′` be laws on a
countable set and `KL(P ‖ P′) ∈ [0, ∞]` their relative entropy. For every set `E` of its points,
`|P(E) − P′(E)| ≤ √(KL(P ‖ P′)/2)`, the right side read `∞` where `KL(P ‖ P′) = ∞`.

Reading: `P`, `P′` are `Q`, `R`, probability measures on the countable `T` with measurable points;
`KL(Q ‖ R)` is `InformationTheory.discreteRelEntropy Q R`, the sum `Σ Q ln(Q/R)` by
`hasSum_logSumTerm_discreteRelEntropy`; `E` is any `A : Set T` (every such set is measurable). The
bound is carried at every real `D ≥ KL(Q ‖ R)` (`hD`, in `[0, ∞]`): at `KL < ∞` take
`D := KL.toReal` for the stated bound; at `KL = ∞` no real `D` qualifies and the stated bound is
`∞`, with nothing to prove; at `D < 0`, `hD` forces `KL = 0`, where `√(D/2)` reads `0`. -/
theorem abs_sub_le_sqrt_of_discreteRelEntropy_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (Q R : Measure T) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {D : ℝ}
    (hD : InformationTheory.discreteRelEntropy Q R ≤ ENNReal.ofReal D) (A : Set T) :
    |(Q A).toReal - (R A).toReal| ≤ Real.sqrt (D / 2) := by
  exact InformationTheory.abs_sub_le_sqrt_of_discreteRelEntropy_le Q R hD A

/-- **E-V-M4** (V.M4, the Gibbs variational inequality). Let `a ≥ 0` and `b > 0` be reals. For every
real `u`, `a u + b ≤ (a ln(a/b) − a + b) + b e^u`, the term `a ln(a/b)` read `0` at `a = 0`.

Reading: `ln` is `Real.log`, whose value at `0` is `0`, so `a ln(a/b)` is `0` at `a = 0`. -/
theorem klReal_gibbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (u : ℝ) :
    a * u + b ≤ (a * Real.log (a / b) - a + b) + b * Real.exp u := by
  exact InformationTheory.klReal_gibbs ha hb u

end PricedGrammars.Book.ChapterV
