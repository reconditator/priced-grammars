# The drawing layer

Draw laws on the labelled copy, the instances the library offers, and parsing by theorem, with what forgetting and
strings keep of a derivation and the two estimation rounds that read counts off the parses (the other rounds are under
`Estimation/` in `MAIN_THEOREMS.md`). The main theorems of
the pricing layer are in `MAIN_THEOREMS.md`; every word is in `GLOSSARY.md`.

## The drawing layer

The library's laws fall in two layers. The **pricing layer** is every grammar, charge, share vector and law the
library builds, installs, carries through a structure change or estimates; there a probability is only the
pricing output. The **drawing layer** produces derivations of the caller's grammar from a pricing output by
drawing from a **draw law**; it builds no grammar, installs no shares and edits no law. The library has no
sampler: it defines the draw law and proves it sound.

A draw law is read off the **rooted labelled copy** of the grammar (`LabeledCopy.rootedCopy`, in
`StructureChange/LabeledCopy`): every rule copied once per label, every production once per label tuple on its
children, and a fresh root with one production per label of the start. A **weight table on the labelled copy**
(`LabeledCopy.IsWeightTableOn`) puts a nonnegative weight on every production, with a **start law** `π` on the
start's labels as its root row; its **live part** (`LabeledCopy.livePart`) keeps the copies the root reaches through
productions of positive weight whose every child can finish, and those productions; the **draw law**
(`LabeledCopy.drawLaw`) is the table's named law on the live part with the root and the labels forgotten
(`LabeledCopy.forget`). The **labelled-copy door** proves it sound:

```lean
-- StructureChange.LabeledCopyDoor — section variables `G`, the labels `Φ` and the start `s`; `ω` any table on
-- the rooted copy, `hr` that the root is productive on the table's support, `hsize` that the size-weighted total
-- of the live table is finite
theorem PricedGrammars.LabeledCopy.door_liveRows (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hsize : NamedLaw.sizeTotal (G := livePart G Φ s ω hr)
      (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) ≠ ⊤) :
    (livePart G Φ s ω hr).Productive ∧
    (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr) ∧
    (livePart G Φ s ω hr).IsPositiveLaw (liveRows G Φ s ω hr) ∧
    (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr) ∧
    ∀ γ : (livePart G Φ s ω hr).ProdFun, (livePart G Φ s ω hr).IsPositiveCharge γ →
      ∃! m, (livePart G Φ s ω hr).IsShareVector m ∧
        (livePart G Φ s ω hr).chart γ m = liveRows G Φ s ω hr
```

The share vector of the last clause is the draw law's **door share vector**: a theorem's object, never formed, and
no draw reads it. `LabeledCopy.drawLaw_theory` adds that, for a weight table whose tree total at the root is nonzero
and whose size-weighted total there is finite, the live part is formed and the draw law is a probability law on the
derivations from `s`, with an explicit mass and finite expected size. Six drawers are instances, each at the pricing
output of an admissible grammar at any share vector:

- the ramp's stage law (the pricing output conditioned on each of the size classes `1, …, J`, the last collecting every
  size from `J` on, and the classes mixed by a positive class factor) is the draw law of the node counter's conditional
  table — `Sweep/Ramp/StageDrawLaw`: `Skeleton.stage_drawLaw_theory`;
- Laps' forced law (the stay row `Laps.stayRow` at an exit rule with laps owed, the pricing output's row elsewhere, a start
  law on the labels) is the draw law of the setting's rows — `Sweep/Laps/ForcedDrawLaw`:
  `Laps.DecoratedSkeleton.forced_drawLaw_theory`;
- for a tree automaton not refused at the start, the law conditioned on acceptance is the draw law of the
  automaton's conditional table — `StructureChange/AutomatonDrawLaws`:
  `Skeleton.TreeAutomaton.conditional_drawLaw_theory`; that conditioning carries `−ln P(A)` of relative
  entropy, and rejection costs its exponential in draws — `StructureChange/ConditioningCost`:
  `Skeleton.TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy`;
- for a target rule and a budget `K`, the reach-label law labels every copy with the budget left: a copy with
  budget `k ≥ 1` left, of a rule other than the target from which the target is reachable through a child, keeps
  only the productions with such a child (the pricing output's row renormalised on them) and hands `k − 1` to one
  such child chosen uniformly; every other copy draws as the pricing output does. It is a probability law of
  finite expected size, at budget `0` it is the pricing output's own law, and it gives the target's occurrence at
  least the probability the pricing output gives it — `StructureChange/ReachLabelLaw`:
  `LabeledCopy.reach_drawLaw_theory`, `LabeledCopy.reachLaw_zero`, `LabeledCopy.reachLaw_occurs_ge`. It is not
  the law given that the target occurs: on a witness grammar the two differ at budget two —
  `Witness/ReachLabelWitness`: `ReachLabelWitness.reachLaw_two_ne_cond_occurrence`;
- for quotas on the same size classes `1, …, J` (nonnegative, summing to one, positive only on classes of positive
  mass under the pricing output), the quota law is the draw law of the node counter's conditional table with the
  quotas as start law; it is the law of the class factor quota ÷ class mass, gives each class its quota, keeps
  the pricing output's odds within each class, and its divergence from the pricing output is that of the quotas
  from the class masses — `StructureChange/QuotaLaw`: `LabeledCopy.quota_drawLaw_theory`;
- for a tree automaton not refused at the start and a factor `w` on its accepting states, the regular mixture is the
  draw law of the automaton's conditional table with the start law at the factor `w`; where `w > 0` it meets the labelled-copy door's
  entry conditions, is a probability law of finite expected size, gives a derivation evaluating to the accepting state
  `q` the mass `w(q)·P(τ)/N` with `N = Σ_{q' accepting} P_𝒜(s, q')·w(q')`, and a rejected derivation none —
  `StructureChange/RegularMixtureTheory`: `Skeleton.TreeAutomaton.regularMixture_theory_chart`. The stage law, the
  quota law and the law conditioned on acceptance are regular mixtures (at the class factor, at the quota factor, zero
  on a class without quota, at the factor `1`) — `StructureChange/RegularMixture`: `Skeleton.stage_regularMixture`,
  `LabeledCopy.quota_regularMixture`, `Skeleton.TreeAutomaton.cond_regularMixture`.

Each table meets the labelled-copy door's entry conditions (`Skeleton.stage_liveConditions`,
`Laps.DecoratedSkeleton.forced_liveConditions`, `Skeleton.TreeAutomaton.conditional_liveConditions`,
`LabeledCopy.reach_liveConditions`; the regular mixture's are part of
`Skeleton.TreeAutomaton.regularMixture_theory_chart`, cited above; that the quota table's live part
is formed and its named law proper is part of `LabeledCopy.quota_drawLaw_theory`).

**The drawers above are each one finite machine on the labelled copy.** A *finite-machine weighting* of a grammar has
finitely many states, a start weight at each and a weight at every state, production and assignment of states to the
production's children; the *run weight* `W(τ)` of a derivation sums, over the ways of putting a state on every node, the
start weight at the root times the product of the weights along the way (`Skeleton.FiniteMachineWeighting`,
`Skeleton.FiniteMachineWeighting.runWeight`, in `StructureChange/FiniteMachineWeighting`). Multiplied into the pricing
output `P` and completed at the root by the start weights, it is a weight table on the labelled copy. When its total
`Z = Σ_τ P(τ)·W(τ)` is positive and the size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` is finite, the table's named law meets
the labelled-copy door's entry conditions, its live part is the *trim part* (the copies the root reaches through
positive weight, each of positive finite total), and its draw law is a probability law giving `τ` the mass
`P(τ)·W(τ)/Z`; `Z = 0` is the refusal (`Skeleton.FiniteMachineWeighting.image_theory`,
`Skeleton.FiniteMachineWeighting.door_theory`, `Skeleton.FiniteMachineWeighting.refusal_theory`, in
`StructureChange/FiniteMachineWeightingImage`). At the pricing output of an admissible grammar a constraint automaton is
the `0/1` case, and the law given acceptance, the stage law, the quota law, the regular mixture, Laps' forced law, the
reach-label law, the window at the caller's own odds (below), a replicating annotation and the size tilt are each the
draw law of a finite-machine weighting (`Skeleton.FiniteMachineWeighting.ofAutomaton_conditional_theory`,
`Skeleton.FiniteMachineWeighting.nodeCounterAt_theory`, `Skeleton.FiniteMachineWeighting.quota_theory`,
`Skeleton.FiniteMachineWeighting.mixture_theory`, `Skeleton.FiniteMachineWeighting.window_theory`,
`Skeleton.FiniteMachineWeighting.forced_theory`, `Skeleton.FiniteMachineWeighting.reach_theory`,
`Skeleton.FiniteMachineWeighting.annotation_theory`, `Skeleton.FiniteMachineWeighting.sizeTilt_theory`, in
`StructureChange/FiniteMachineWeightingCorollaries`, on the constructors of
`StructureChange/FiniteMachineWeightingInstances`). `Witness/FiniteMachineWeightingWitness` shows that a finite total
alone does not give a subcritical named law (`FiniteMachineWeightingWitness.witness_C_theory`) and that the runs on one
derivation add (`FiniteMachineWeightingWitness.witness_N_theory`).

**Exactly which weightings have a door share vector.** The two conditions above are also necessary. For a nonnegative
`P`, a finite-machine weighting has a door share vector exactly when `Z` is nonzero and `Σ_τ |τ|·P(τ)·W(τ)` is finite,
and exactly then a measure proportional to `P(τ)·W(τ)` is the image, under some map, of a proper subcritical law on some
grammar with finitely many rules (`Skeleton.FiniteMachineWeighting.hasDoorShareVector_tfae`, in
`StructureChange/FiniteMachineWeightingDoorCriterion`). A weighted automaton on the words of a grammar is the case
whose states are the pairs of the automaton's states and whose run weight is the automaton's weight of the yield
(`Skeleton.BodyAssignment.yieldWeighting`, `Skeleton.BodyAssignment.hasDoorShareVector_yieldWeighting_tfae`, in
`StructureChange/YieldWeighting`). At a proper subcritical `P`, a run weight bounded on the derivations from the start
is enough once `Z` is not zero (`Skeleton.FiniteMachineWeighting.hasDoorShareVector_of_runWeight_le`). A bound is not
necessary, and a positive finite total is not enough (`LetterWeightWitness.exists_letterAutomaton_unbounded`,
`LetterWeightWitness.letterAutomaton_at_wall`, in `Witness/LetterWeightWitness`).

**The copies are one copy.** The drawing layer's copy and the pricing layer's synchronised copy are one object,
differing only in what is done with the table: drawn from and forgotten, or installed as a share vector. The rooted
labelled copy with an automaton's states as labels is the state synchroniser's skeleton under a fresh root
(`LabeledCopy.rootedCopy_eq_stateSynchronizer_addStart`, in `StructureChange/LabeledCopyIdentification`, any grammar
and any start law). For a tree automaton not refused at the start, the live part of its conditional table at the factor
`1` is isomorphic, as a skeleton with a start, to the constrained grammar restricted to its productive part and
preconditioned; the isomorphism carries the named law of the table to the conditional rows, and CONSTRAIN's conditional
share vector, read through it, prices the named law of the table at the read charge — the door share vector there is
CONSTRAIN's (`Skeleton.TreeAutomaton.conditional_liveRows_skeletonIso`; at any positive factor the named law is
the conditional rows with the start row of that factor, `Skeleton.TreeAutomaton.liveRows_conditionalTable_eq`).
The live part of the stage table is the counter skeleton by the same isomorphism, and the counter skeleton's share
vector of the class factor, read through it, is the door share vector (`Skeleton.stage_liveRows_skeletonIso`, in
`Sweep/Ramp/CounterSkeletonIdentification`). Laps' decorated skeleton is neither rooted nor preconditioned, so it is
compared copy by copy below the root: from every copy the root reaches, the live part of the forced table agrees with
the decorated skeleton, the named law is the masked rows, and every share vector pricing it at the lifted charge is the
decorated skeleton's share vector (`Laps.DecoratedSkeleton.installedShares`, a reading no draw uses) on the matched
copies (`Laps.DecoratedSkeleton.forced_liveRows_reachAgreement`, in `Sweep/Laps/ForcedIdentification`); the root row,
the setting's start law, is not compared.

The conditional drawer is read at named automata. The **windows** — the production-counter window (the number of
uses of a production, capped at `J`, lies in `[a, b]`; `Skeleton.productionWindow`) and the height window
(the height lies in `a, …, b`; `Skeleton.heightWindow`), both in `StructureChange/DrawLawInstances` — are tree
automata, so for a window not refused at the start the law given the window is the draw law of its conditional
table, at `−ln P(window)` of relative entropy and that exponential in rejection draws, by the conditioning
theorems above read at the window. **Coverage conditioning** reads them at the coverage automaton of a rule
(`Skeleton.coverageAutomaton`: does the rule occur?) or of a finite set of rules
(`Skeleton.coverageAutomatonOf`: does every rule of the set occur?), in `StructureChange/DrawLawReadings`. On
an admissible grammar every rule occurs in some derivation from the start, so conditioning on a rule's occurrence
is never refused (`Skeleton.coverageAutomaton_not_isConstrainRefused`); the law given that the rule occurs
is the regular mixture of its coverage automaton at the factor `1`, at `−ln P(occurs)` of relative entropy and
`P(occurs)⁻¹` mean rejection draws (`Skeleton.occurrence_conditioning_theory`; for a set,
`Skeleton.occurrenceOf_conditioning_theory`, under the hypothesis that some derivation from the start uses
every rule of the set); and it gives occurrence probability one, while the reach-label law gives it at least the
pricing output's probability (`Skeleton.cond_occurrence_eq_one_and_le_reachLaw`) — all in
`StructureChange/CoverageConditioning`.

**Conditions on the words: the yield automaton.** A grammar carrying production bodies reads every derivation as
a token word, its ordered yield (`Skeleton.BodyAssignment.yield`), and every regular condition on the words
is a constraint automaton. A **token checker** (`TokenChecker`, in `StructureChange/YieldAutomaton`) is a
deterministic finite automaton on the tokens, bridged to mathlib's `DFA` (`TokenChecker.toDFA`): every regular
language is a checker's language (`TokenChecker.exists_tokenChecker_of_isRegular`) and conversely. Its **yield
automaton** (`TokenChecker.yieldAutomaton`) is the deterministic bottom-up tree automaton whose state at a
derivation is the effect of the derivation's ordered yield on the checker — the map sending each checker state to
the state reached after reading the yield — composed along each body from one checker step per token and the
children's effects at the references. It evaluates every derivation to the effect of its
yield (`TokenChecker.evalState_yieldAutomaton`) and accepts exactly the derivations whose yield the checker
accepts (`TokenChecker.isAcceptedBy_yieldAutomaton_iff_accepts`). The instances, in
`StructureChange/YieldAutomatonInstances`: one sentence (`TokenChecker.sentenceChecker`), a prefix
(`TokenChecker.prefixChecker`), a token-length window (`TokenChecker.tokenWindowChecker`), and any checker for a
regular pattern; the sentence instance accepts exactly the derivations yielding the
sentence, its string observation (`TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs`). A constraint
automaton is deterministic, and determinism loses no condition: a nondeterministic bottom-up automaton — a kept set
of the state synchroniser with accepting states, accepting a derivation on which an accepting state carries a run —
is checked by the deterministic tree automaton on sets of its states that the subset
construction gives, which evaluates every derivation to the set of states carrying a run
(`Skeleton.subsetAutomaton`, `Skeleton.subsetAutomaton_theory`, in
`StructureChange/AutomatonDeterminisation`; `2^|Q|` states, not minimised).

What is stated above for a tree automaton then reads verbatim in the words' terms, in
`StructureChange/YieldConditioning`. CONSTRAIN by the yield automaton is refused exactly when no derivation from
the start has an accepted yield (`TokenChecker.isConstrainRefused_yieldAutomaton_iff`) — for a sentence, exactly
when the sentence is not in the language of the start (`TokenChecker.isConstrainRefused_sentenceChecker_iff`), and
the probability of the sentence is the mass of the accepted set (`TokenChecker.sentenceChecker_stringObs_theory`).
Otherwise, on an admissible grammar at a share vector: the conditional rows are proper, strictly positive and
subcritical, and at every positive charge exactly one share vector, the conditional share vector, prices to them
(`TokenChecker.yieldAutomaton_conditional_law_theory`); the law given an accepted yield is the draw law of the
conditional table (`TokenChecker.yieldAutomaton_conditional_drawLaw_theory`), for a sentence the posterior over
its parses (`TokenChecker.sentenceChecker_conditional_drawLaw_theory`); conditioning costs `−ln P(A)` of relative
entropy and `1/P(A) = e^D` rejection draws in expectation (`TokenChecker.yieldAutomaton_conditioning_cost_theory`),
for a sentence its surprisal `−ln P(𝐰)` (`TokenChecker.stringObs_conditioning_cost_theory`); two checkers compose
by the product, of their yield automata or of the checkers (`TokenChecker.prod`, in
`StructureChange/YieldAutomatonProduct`; `TokenChecker.yieldAutomaton_prod_theory`), and a checker composes with
any tree automaton (`TokenChecker.yieldAutomaton_prod_structure_theory`); and, where the pricing is the size tilt
of a caller's table that gives some accepted yield in the window a positive weight, the window on the size (the number
of derivation nodes) at the yield automaton gives each derivation with an accepted yield and a size in the window the
mass of its weight over the window's total of the accepted yields (`TokenChecker.yieldAutomaton_window_theory`).

The size of the yield automaton is stated per instance, never carried from one instance to another
(`StructureChange/YieldAutomatonBounds`, on every grammar carrying bodies): its **reachable effects**
(`TokenChecker.reachableEffects`, the effects of the yields the grammar produces) number at most `n(n + 1)/2 + 2` for a
sentence of `n` tokens, whatever repeats (`TokenChecker.ncard_reachableEffects_sentenceChecker_le`), at most `b + 2` for
a token-length window `[a, b]` (`TokenChecker.ncard_reachableEffects_tokenWindowChecker_le`), and at most `|K|^|K|`, the
maps on its states, for any checker with `|K|` states (`TokenChecker.ncard_reachableEffects_le`); and a checker exists
that needs them all: for every `k ≥ 1`, on `S → ⟨S⟩⟨S⟩ | a | b | c`, three tokens acting on `Fin k` as a rotation, a
swap and a collapse make all `k^k` maps live, and different effects are told apart by a context
(`YieldAutomatonWitness.fullChecker_reachableEffects_theory`, in `Witness/YieldAutomatonWitness`). A condition on the
words is a condition like any other: the call selects whether the drawing layer draws given it or CONSTRAIN installs the
base given the event, never an estimate, and an observation changes the caller's own grammar only through counts.

**The span form.** A sentence has a second presentation, read on copies rather than on effects: its **span form**
(`TokenChecker.spanForm`, in `StructureChange/PairLabelSynchronizer`) is no new automaton but a kept set of the state
synchroniser over pairs of checker states — the **pair-label kept set** of the sentence checker
(`TokenChecker.pairLabelMask`), whose copy `⟨R, (i, j)⟩` is the CKY item "`R` spells the words `i + 1, …, j`" and
whose kept labels are the splits of `i, …, j` along a body. A derivation has a run of it
from `(0, |w|)` exactly when its yield is the sentence, and that run is unique
(`TokenChecker.run_spanForm_start_nonempty_iff`, `TokenChecker.run_spanForm_subsingleton`); for any checker, a run
of the pair-label kept set from `(k, q)` exists exactly when the checker reading the yield from `k` ends at `q`
(`TokenChecker.run_pairLabelMask_nonempty_iff`). **Marked constituents** drop the copies whose span crosses a mark
(`TokenChecker.markedSpanForm`): a run from `(0, |w|)` exists exactly when the yield is the sentence and every
node's span respects the marks (`TokenChecker.run_markedSpanForm_nonempty_iff`), and each rule has at most
`(|w| + 1)²` copies among those the start copy keeps (`TokenChecker.card_copies_le_sq_of_subset_spanForm`).

What the span form prices is the posterior over the parses (`StructureChange/SpanFormConditional`). On an
admissible grammar at a share vector, the span form of `w` is unrefused exactly when `w` is in the language; then
the named law of the pricing carried to its kept productions gives a derivation forgetting to the parse `τ` the
mass `P(τ)/P(O_w)`, it is the draw law of the span form's kept-label table on the rooted labelled copy, and the
span form and CONSTRAIN by the sentence checker have one derivation set through forgetting
(`TokenChecker.spanForm_sentence_theory`); marks keep the runs unique (`TokenChecker.markedSpanForm_theory`). This
is one case of a general fact about kept sets: at any kept set of a synchroniser under which the start copy can finish
and every derivation has at most one run from it, the named law of the carried pricing is the law given "admits a run" —
proper, strictly positive, subcritical, priced at exactly one share vector at every positive charge, with the expected
count of a production the sum of its copies' expected uses (`Skeleton.Synchronizer.uniqueRun_conditional_theory`, in
`StructureChange/UniqueRunConditional`) — and it is a draw law through the labelled-copy door, of the kept-label table
at the point start law (`Skeleton.Synchronizer.uniqueRun_drawLaw_theory`, in `StructureChange/UniqueRunDrawLaw`);
CONSTRAIN state by state and the two depth masks are instances (`Skeleton.transitionMask_uniqueRun_theory`,
`Skeleton.depthMask_uniqueRun_theory`). **Where a constituent sits** (`StructureChange/SpanFormConstituents`): under the
posterior over the parses respecting the marks, the expected number of `R`-constituents on the words `i + 1, …, j` is
the expected visits of the copy `(R, i, j)`, a pricing output of the span grammar — the drawn visitation at the share
vector the chart reads off the named law, at every positive charge (`TokenChecker.markedSpanForm_position_theory`). It
is an expected count, not claimed as the probability that some `R`-constituent sits there (a parse may put two `R`-nodes
on one span). `Witness/SpanFormWitness` sizes one: on `S → ⟨S⟩⟨S⟩ | a`, the sentence `a a a` has two parses, its span
grammar the six copies `(S, i, j)` with `i < j`, and the mark `(0, 2)` keeps one parse
(`SpanFormWitness.witness_theory`).

For every condition — chosen or observed — the call selects what is done with it: the drawing layer draws given
it and installs nothing; CONSTRAIN installs the base given the event (the share vector of the conditional law on
the constrained grammar), never as an estimate; and an observation changes the caller's own grammar only through
counts (ESTIMATE, expectation-maximisation in shares). The library takes no view on which the caller should call.

**The window at the caller's own odds.** A caller's table `ω` may also be drawn from directly, for as long as the caller
likes, whether or not a derivation under its own law finishes almost surely. Let `P_x` be the pricing output of an
admissible grammar equal to the size-tilted reading of `ω` at a scale `x` (the pricing of the recast table, imported
exactly). The regular mixture of `P_x` by the node counter cut to a size window `[a, b]` below its cap
(`Skeleton.windowedNodeCounter`), at the factor `x^{−(k+1)}` on the counter's state `k` (the size `k + 1`) that undoes
the tilt (`Skeleton.windowSizeFactor`), when `ω` gives some derivation of the window a positive weight, meets
the labelled-copy door's entry conditions, is a probability law of finite expected size, and gives a derivation of the
window the mass `Π_τ ω / W_[a,b]` and every other derivation none — the caller's own odds on the window
(`Skeleton.regularMixture_windowedNodeCounter_theory`). It is the same law at every scale and every pricing of the
reading (`Skeleton.regularMixture_windowedNodeCounter_eq`), and the same holds on the derivations any tree
automaton accepts, through its product with the windowed counter
(`Skeleton.regularMixture_prod_windowedNodeCounter_theory`) — all in `StructureChange/WindowAtOwnOdds`. A table
with zero entries or dead rules is covered on the caller's own grammar: the window priced on the table's live support
and pushed forward by forgetting that support gives every derivation of the caller's grammar in the window the mass
`Π_τ ω / W_[a,b]`, `W_[a,b]` the table's own mass of the window, and every other derivation none; the live support's
admissibility is a hypothesis (`Skeleton.regularMixture_windowedNodeCounter_liveTable`, in
`StructureChange/WindowLiveSupport`). A **run on a window** is a sequence of independent draws from that law: along it
the sample means of every real statistic converge almost surely, the importance identity reads `P_x` from the window law
for statistics vanishing off the window, and the importance-weighted sample means converge almost surely to their
`P_x`-means (`Skeleton.regularMixture_windowedNodeCounter_run`, `Skeleton.regularMixture_prod_windowedNodeCounter_run`,
in `StructureChange/WindowRun`). `Witness/WindowOwnOddsWitness` computes one: the critical table `(1/2, 1/2)` on
`S → ⟨S⟩⟨S⟩ | ε` at `x = 4/5`, window `[1, 5]`, each derivation of size `1`, `3`, `5` the mass `8/11`, `2/11`, `1/22`
(`WindowOwnOddsWitness.window_own_odds_witness`). The interface selects the path: RECAST then IMPORT asks for a grammar;
a draw given the caller's table asks for the window and installs nothing.

A draw law `Q` is read against the pricing output `P` by its **density** `Q{τ}/P{τ}` (`Skeleton.drawDensity`, in
`StructureChange/DrawLawReadings`): for `P` and the table's named law proper and subcritical,
`Skeleton.drawDensity_drawLaw` writes it as the named law's fibre sum over the labelled derivations that forget to `τ`,
divided by `P(τ)`, and `LabeledCopy.drawDensity_drawLaw_eq_div_treeTotal`, for a table meeting the labelled-copy door's
entry conditions, as `(Σ_{t ↦ τ} Π ω) / Z_ω(root) / P(τ)` where `P{τ} ≠ 0`. A mean under the pricing output is read from
draws of `Q` by the **importance identity** `∫⁻ f dP = ∫⁻ f·(P{τ}/Q{τ}) dQ`, which holds wherever `Q` charges every
derivation that `f·P` charges (`MeasureTheory.lintegral_eq_lintegral_mul_singleton_div`, in
`Classical/Probability/ImportanceIdentity`, with the conditional law's constant ratio `P(A)` in
`ProbabilityTheory.cond_importance_reading`); the **importance estimate** (`Skeleton.importanceEstimate`) is its sample
mean over finitely many draws. That domination is proved, at the pricing output of an admissible grammar, for the stage
law (truncation `J ≥ 1`, class factor `f > 0`) at every statistic (`Skeleton.stage_factorLaw_singleton_ne_zero`), for
the regular mixture at statistics vanishing off the accepted derivations
(`Skeleton.TreeAutomaton.regularMixture_singleton_ne_zero`), for Laps' forced law at statistics vanishing off its
support (`Laps.DecoratedSkeleton.forcedLaw_singleton_ne_zero`), and for the reach-label law at every derivation in which
the target occurs (`LabeledCopy.reachLaw_singleton_ne_zero`).

On names: the *draw law* is the drawing layer's; the law a pricing's rows give on the grammar is the *priced law*,
and on the cut arm of the flag (`Skeleton.cutIf`) the *cut law*, a pricing-layer object whose Lean names keep the word
`drawn` (`Skeleton.drawnChart`, `Skeleton.drawnUses`); *drawn rows* in these pages are the rows a pricing gives, on either arm,
not the drawing layer's; `docs/GLOSSARY.md` lists them all.

### Parsing by theorem

A parser asks a priced grammar which parses a sentence has and at what odds, how surprising the sentence is, what
the counts behind it are, and what may come next. On an admissible grammar with bodies at a share vector `m`, `P`
its pricing output, each question is a theorem about the yield automaton of a token checker — the sentence checker
of `w`, the prefix checker of `u`, the token-window checker of `[a, b]` — read through CONSTRAIN and the conditional
draw law (`StructureChange/SentenceParsing` unless named otherwise). Parses are derivations: an ambiguous sentence
has several, each with its own mass. Everything is on the pricing's own arm, not the cut arm.

- **The parses at their posterior odds.** Forgetting is a bijection from the derivations of the constrained
  grammar of `w` onto the parses of `w`, and the conditional draw law gives each parse `τ` the mass `P(τ)/P_m(w)`
  and every other derivation none (`TokenChecker.sentenceChecker_parses_theory`). The posterior is thus a pricing:
  the conditional rows on the constrained grammar, at the conditional share vector.
- **Recognition, surprisal, perplexity.** `w` is recognised exactly when CONSTRAIN is not refused; then
  `P_m(w) > 0` and the surprisal `−ln P_m(w)` is the relative entropy of the posterior from `P`; over observation
  data on sentences of the language, the weighted mean surprisal is `−ln` of the fit of the law at `m` — the code
  length of the fit — and its exponential, the perplexity, is the reciprocal of the fit
  (`TokenChecker.sentenceChecker_recognition_theory`).
- **The k best, by enumeration.** For any constraint automaton whose accepted set `O` is nonempty (a sentence's
  parses among them), a derivation of the constrained grammar forgetting to `τ` has `τ ∈ O` and posterior mass
  `P(τ)/P(O)` (`Skeleton.TreeAutomaton.prob_conditionalRows_eq_div`); the posterior's derivations are listed
  in the canonical order by size and in the probability order (the more probable first, ties by the canonical
  order), each a bijection onto an initial segment of `ℕ` (onto `ℕ` when infinite), with a certificate by a size
  bound and a tail bound that locates the first `k`, and some size bound always certifying them
  (`Skeleton.TreeAutomaton.constrainedForest_enumeration_theory`, in `StructureChange/PosteriorForest`).
- **The counting bridge: the E-step on the constrained grammar** (expected production counts on the intersection
  grammar, in standard terms; the acceptance masses it conditions on are the inside probabilities of parsing). The
  expected uses of a production of `G` under the law given acceptance by any constraint automaton are the sum, over
  its copies in the preconditioned constrained grammar, of their expected uses at the conditional share vector, at any
  positive charge of that grammar (`Skeleton.TreeAutomaton.expectedCountsUnder_cond_isAcceptedBy`, with
  `Skeleton.TreeAutomaton.copyExpectedUses`, in `StructureChange/ConstrainedCountingBridge`; the general
  bridge through an injective forgetting is `Skeleton.expectedCountsUnder_eq_sum_drawnUses_of_injective`, in
  `Estimation/CountingBridgeForget`). For a sentence, and for the posterior mixture of a corpus of sentences as
  the weighted sum (`TokenChecker.sentenceChecker_countingBridge_theory`), these are the expected counts that
  expectation-maximisation in shares takes: its E-step on sentences is a pricing computation of the library's own.
- **Token windows, prefixes and the next token.** The law given a token-length window is the conditional draw law
  of its checker (`TokenChecker.tokenWindowChecker_drawLaw_theory`). A prefix `u` is viable exactly when CONSTRAIN
  is not refused, that is when some yield begins with `u`; then `P` given the prefix, the law of its completions, is
  the conditional draw law, and the conditional rows are proper, strictly positive, subcritical and priced at
  exactly one share vector at every positive charge (`TokenChecker.prefixChecker_completion_theory`). The
  probability of the next token `t` given `u` is the ratio of acceptance masses `P(u ++ [t]) / P(u)` of the prefix events
  (`TokenChecker.prefixChecker_nextToken_theory`).
- **Tempering commutes with conditioning** (`StructureChange/ForestTempering`). The escort of the posterior at an
  exponent `θ` gives a derivation over `τ ∈ O` the mass `P(τ)^θ / Σ_{σ ∈ O} P(σ)^θ` and is priced at exactly one
  share vector of the constrained grammar, above the posterior's abscissa of convergence (its discovery exponent, at
  most the base's) or at every `θ ≥ 0` on a finite forest; above the base's abscissa of convergence it is the
  conditional of the base's escort (`Skeleton.TreeAutomaton.constrainedGrammar_escort_theory`). The geometric mixture
  of two posteriors at `α ∈ [0, 1]` is the conditional of the geometric mixture of the two pricings, priced the same
  way (`Skeleton.TreeAutomaton.constrainedGrammar_geometricMixture_theory`). The arithmetic average of two
  posteriors is in general no pricing: when they differ below two distinct sibling references, every strict convex
  combination is the law of no proper rows of the constrained grammar, subcritical or not
  (`Skeleton.TreeAutomaton.posteriorAverage_not_singleton_eq_prob`).

`Witness/SentenceParsingWitness` computes one: on `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` at equal shares and the
unit charge, the sentence `a` has two parses, through `U` and through `T`, at the odds `1/2 : 1/4`, posterior `2/3 : 1/3`, and surprisal
`ln (4/3)` (`YieldAutomatonWitness.letter_posterior_theory`). A sentence with marked constituents is read on the
span form above, where the constituent positions are priced.

**What forgetting keeps of discovery.** Reading each draw through a map of the derivations — its yield, a coarser
label, any forgetful reading — is drawing from the image law; in this passage the derivations are drawn from a priced law, on either arm.
Merging derivations can only slow discovery: run by run the distinct images are at most the distinct derivations, and
the image exponent is at most the discovery exponent (`ImageDiscovery.lawExponent_map_le_discoveryExponent`, in
`StructureChange/ImageDiscovery`). When at most `K` derivations of positive mass share an image (bounded fibres), the
image exponent is the discovery exponent and, on a productive skeleton, the limit statements of discovery hold for the
images unchanged (`ImageDiscovery.lawExponent_map_eq_discoveryExponent`, `ImageDiscovery.discovery_limits_map`).
Without bounded fibres the gap can be strict: on `A → a⟨A⟩ | a⟨A⟩ | e`, two stays with the same body, at the
unit charge and the shares `(9/8, 9/8, 3/4)`, the discovery exponent is `1/2` and the string exponent `0`
(`StringExponentGap.string_exponent_gap_witness`, in `Witness/StringExponentGapWitness`), and a yield that is
a fixed function of its length always has string exponent `0`
(`Skeleton.BodyAssignment.lawExponent_map_yield_eq_zero_of_length`, in `StructureChange/YieldLengthExponent`). Under a
map that keeps the size, the image pressure is at most the pressure of the rows at every order in `(0, 1]` and at
least it at every order `β ≥ 1` (`Skeleton.lawPressure_map_le_pressure`, `Skeleton.pressure_le_lawPressure_map`, in
`StructureChange/ImagePressure`).

**What strings keep of a derivation.** Reading a priced law (any admissible charge, a closed share vector passing the
gate, either arm) through the yield gives the string law. The string entropy is at most the derivation entropy, with
equality exactly when the bodies are unambiguous on the support of the law
(`Skeleton.BodyAssignment.tsum_negMulLog_stringObs_le`, `Skeleton.BodyAssignment.tsum_negMulLog_stringObs_eq_iff`);
the divergence of two string laws is at most the relative entropy of the laws, with equality, when that is finite,
exactly when the parse posteriors agree at every word the first law charges
(`Skeleton.BodyAssignment.discDiv_stringObs_le`, `Skeleton.BodyAssignment.discDiv_stringObs_eq_iff`); and under bodies
unambiguous from the start, two closed share vectors passing the gate give the same string law exactly when they agree
on every rule the first visits with positive probability (`Skeleton.BodyAssignment.shareLaw_stringObs_eq_iff`), all in
`StructureChange/YieldInformation`. A word has finitely many parses exactly when no rule a parse of it visits lies on
a *yield-neutral cycle*, a cycle of the dependency graph whose productions carry no token and along which every side branch can yield the empty word
(`Skeleton.BodyAssignment.parseCount_ne_top_iff`, in `StructureChange/YieldParseCount`). `Witness/ParseCountWitness`
gives `s → ⟨s⟩ | a`, on which `a` has infinitely many parses (`YieldAutomatonWitness.cycle_parseCount_theory`);
`Witness/ParsePosteriorWitness` gives equality in data processing on an ambiguous grammar, and a law on whose support
the yield is injective whose strings still do not identify its shares
(`ParsePosteriorWitness.posterior_equality_theory`, `ParsePosteriorWitness.support_injective_not_identified`);
`Witness/StringIdentificationWitness` gives a grammar whose strings fix one product of two drawn rows and nothing
else, and an ambiguous grammar whose strings identify its share vectors
(`YieldAutomatonWitness.string_partial_identification`, `StringIdentificationWitness.ambiguous_identified`).

#### Annealed and Viterbi EM, by the share map

The program measures and the caller selects: for observations accepted by constraint automata it hands back the
tempered counts and the best parses as data, and both rounds enter by the share map as TARGET at those counts (the share
vector whose law has given expected uses: `Skeleton.countSystemShares` at a flow-conserving, anchored count vector,
gated closed by `Skeleton.countSystemShares_of_anchored`). Nothing tempered steers the program's own rounds, and EM in
shares is unchanged; that is why the two ascent facts are about the tempered fit and the best-parse fit, not about EM's
fit.

- **The tempered counts.** At an exponent `θ` above the abscissa of convergence of each observation's forest (or
  `θ ≥ 0` on a finite forest), the escort of order `θ` of the posterior gives each parse `τ ∈ O` the mass
  `P(τ)^θ / Σ_{σ ∈ O} P(σ)^θ` and is priced at exactly one share vector of the constrained grammar; its expected uses,
  read through the counting bridge at that share vector, are measured, never installed: per observation a
  flow-conserving count vector of root mass one, and their `ω`-weighted sum (`Skeleton.escortCountTable`) conserves
  flow and is anchored (`Skeleton.TreeAutomaton.temperedCounts_theory`,
  `Skeleton.TreeAutomaton.escort_counts_theory`).
- **The annealed round never lowers the tempered fit.** At `θ > 0` in that range, TARGET's share vector at the tempered
  counts is gated closed, prices by its support mask and has those expected uses, and the tempered fit
  `L_θ = (1/θ) Σ_i ω_i ln Σ_{τ ∈ O_i} P(τ)^θ`, in `(−∞, +∞]` (`+∞` when the round lifts an abscissa of convergence above
  `θ`), does not fall across it; at `θ = 1` it is the plain EM round (`Skeleton.emStep`) and `L_1` the log of EM's fit
  (`Skeleton.annealedRound_theory`).
- **The best parse and the Viterbi round.** For a non-refused automaton, the first derivation of the probability
  order on the constrained forest exists and forgets to a most probable member of the accepted set
  (`Skeleton.TreeAutomaton.constrainedForest_bestParse`). The Viterbi round is TARGET at the `ω`-weighted uses
  of the best parses, the share vector the plug-in gives that corpus (`Skeleton.Corpus.plugInEstimate`; the
  theorem is stated as the plug-in's, at any chosen `τ_i ∈ O_i`): it is gated closed, prices by its mask, gives every
  `τ_i` positive mass, admits a best parse of every observation and scores the `τ_i` no lower than the start did, so
  at best parses the best-parse fit `Σ_i ω_i ln max_{O_i} P` never falls
  (`Skeleton.ObservationData.viterbiRound_theory`).

Each is one round from a share vector (a closed start is not covered) on the pricing's own arm; nothing is claimed
about EM's fit at `θ ≠ 1`. Drawing parses from the escort of the posterior and estimating from the draws is supported
and is a different algorithm. `Witness/AnnealedRoundWitness` (`YieldAutomatonWitness.letter_tempered_theory`), on the
grammar above: parses of `a` at `1/2` and `1/4`, powered mass `5/16` at `θ = 2`, tempered masses `4/5` and `1/5` (the
posterior's `2/3` and `1/3`), best parse the one of mass `1/2`. Modules: `StructureChange/TemperedCounts`,
`Estimation/AnnealedRound`, `StructureChange/BestParse`, `Estimation/ViterbiRound`, `Witness/AnnealedRoundWitness`.
