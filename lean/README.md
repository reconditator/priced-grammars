# priced-grammars

**Stochastic context-free grammars that cannot leave subcriticality, proved in Lean 4 over mathlib.** The library
prices a grammar — a positive charge on every production and a share vector — and reads the probabilities off the
fixed point of a harmonic-mean operator. Every grammar it builds is proper, positive on every production it keeps, and
subcritical by construction, and every proper, strictly positive, subcritical grammar is reached.
3,464 modules and 51,508 declarations (auxiliaries the compiler generates counted, private declarations not), no
`sorry`, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; the companion book's results are
stated as 5,352 Lean theorems in `Book/`, each proved from the library.

**Quick start.** With Lean's version manager `elan` installed (Lean `v4.33.0`, mathlib `v4.33.0`):

```sh
# at the top of the repository, where lakefile.toml stands
lake exe cache get          # mathlib's prebuilt oleans
lake build                  # the library and the book's statements
bash lean/checks/check.sh   # the axioms, the fence, the generated files and counts, this page's example, the names the pages quote
```

This folder holds the sources of the package; the repository also holds the book and a Python reference implementation. To verify all of it
from a clean room, with the toolchain, mathlib and every dependency pinned, use the container at the top of the repository
(its `README.md` says how).

([Using the library](#using-the-library) has the `lakefile.toml` lines for a dependent project.)

**Where things are.** [`docs/`](docs/README.md) — architecture, main theorems, the derivation law, the drawing
layer, glossary, design decisions, verification. The book, *Stochastic Context-Free
Grammars and the Harmonic Mean*, links each of its results to this repository (see [The manuscript](#the-manuscript)).
[`CITATION.cff`](../CITATION.cff) · [`LICENSE`](LICENSE) (Apache 2.0) · [`CHANGELOG.md`](CHANGELOG.md) ·
[`CONTRIBUTING.md`](../CONTRIBUTING.md).

**Verified by** `lake build`, two axiom records and a check of the axioms of every compiled declaration, a
forbidden-token fence and an import fence, a check of the generated files and of the counts printed on these pages,
the compilation of the example below, and a check of the declaration names the pages quote, all run by
`bash lean/checks/check.sh`, in the container and in CI, which adds `lake lint`; the longer checks are in `checks/`
([`docs/VERIFICATION.md`](docs/VERIFICATION.md)).

## What this library is

A Lean 4 library, over mathlib, for stochastic context-free grammars — a context-free grammar with a probability on
each alternative of each rule, whose derivations are the family trees of a multitype branching process — and for what
practice does to them: combining two, smoothing toward a prior, damping an update, pruning a production, drawing long
or varied derivations, changing the grammar's structure. Each of these can tip a grammar out of **subcriticality**: at
that edge and past it the expected size of a derivation is infinite from some rule, and past it a derivation can fail
to finish at all. The table itself does not show it; Booth and Thompson's test on its mean matrix does, afterwards,
and a table can fail it. The library's answer is to produce the probabilities rather than choose them, and to prove that
what is produced is safe.

**The mechanism.** Put a positive **charge** `γ(p)` on every production `p` (at the **unit charge** every production
costs one, and a derivation's charge is its number of nodes). Write `Γ̄(R)` for the expected accumulated charge of
a derivation from the rule `R`, and `Γ̄(p) = γ(p) + Σ_S c_p(S)·Γ̄(S)` for the expected charge of committing to `p`
(`c_p(S)` counts the references of `p` to the rule `S`). A **share vector** `m` gives each production of a rule a
positive share, the shares of a rule summing to its number of productions `n_R` (equal shares are all ones). A
production is chosen in proportion to share ÷ expected cost,

```
P(p | R) = m_p · Γ̄(R) / (n_R · Γ̄(p)),
```

and since the probabilities of a rule sum to one, `Γ̄(R)` is the share-weighted harmonic mean of the `Γ̄(p)`: the
expected charges, called the *solved charges*, are the fixed point
of the **charged operator** `Φ(x)(R) = n_R / Σ_p m_p / (γ(p) + Σ_S c_p(S)·x(S))`
(`ChargedOperator/`). On every admissible grammar there is exactly one nonnegative fixed point at every positive charge
and share vector; the probabilities are read off it — the **pricing output** — and are never an input. At the unit charge
`Γ̄(R)` is the expected size of a derivation from `R`, the expected derivation length of Wetherell's survey, in hand
before a derivation is drawn.

**The payoff.** On a productive grammar, at any positive charge, the map from share vectors to probability tables —
**the chart** — is a bijection onto the *safe* tables: proper, strictly positive and subcritical, that is, the mean
matrix's spectral radius below one and hence a finite expected size; this is stronger than the consistency of SCFG
practice (every derivation finishes with probability one), which a strictly positive table at radius exactly one, a
*critical* table, also has on a productive grammar, although from some rule its expected size is infinite
(`ChargedChartBijection.chart_bijection`, `Skeleton.finishing_positiveLaws_frontier`,
`DerivationLaw.spectralRadius_lt_one_iff_tsum_ne_top`). Every safe table a user already holds is the pricing of
exactly one share vector, at every positive charge. The safe tables are not a convex set in the probabilities — the
midpoint of two safe tables can be supercritical (`Witness/ShareMixingWitness`) — but every share vector is a grammar,
so averaging, stepping, damping and fitting done in shares never leave the safe region. That is the library's one rule:
of the grammars it builds, no probability is chosen or edited; a table given from outside enters through the chart, as
the share vector it is the pricing of.

**What is proved.** On that base: the law on complete derivations and its measurements — size, visitation, moments,
entropy, divergence, collisions, the census by size (`DerivationLaw/`); the solver that computes the solved charges
and certifies them, a Newton–policy iteration (each step solves the affine tangent equation of the charged operator,
as a policy-iteration step does) that gains at least one bit per step when it starts at a **supersolution**, a vector
`x ≥ 0` with `Φ(x) ≤ x`, which bounds the solved charges from above (`Solver/`); **cost families**, each a recipe that
puts a charge on every grammar, among them those whose charge on a strongly connected component is computed from the
pricing of the components below it, with the **Diversity family** as the worked instance: there a production costs
less, the more varied the derivations it leads to below its component (`Charge/`, `Diversity/`); the sweep toward
longer and more varied derivations — Laps and the ramp — which moves no share of the grammar (`Sweep/`); estimation in
shares — relative frequency, EM, MAP, Viterbi and annealed rounds, split–merge, Newton tuning — every estimate and
every round read as shares (positive, or closed with zeros where productivity still holds) and priced by the chart, so
its output is subcritical (`Estimation/`); the structure changes — duplication, merge, lift, union, composition,
constraint by an automaton, masks — with what each keeps (`StructureChange/`); parsing read as theorems, the parses of a
sentence at their odds, its surprisal and the counts behind it;
and the drawing layer, where each law that derivations are drawn from without changing the grammar (the
sweep's, the law given that a condition on the derivation holds, a mixture of such laws) is one finite machine run on
a copy of the grammar whose rules carry extra labels.

The pricing also has a form on countable skeletons, with rules of any type and countably many productions at a rule
(`Countable/`). There a fixed point of the pricing need not be an expected charge, and there may be several. For
instance, on a productive skeleton whose charges all lie above one positive number, the chart is a bijection from the
share profiles (positive shares that sum to one at every rule, not to `n_R`) whose least fixed point is the expected charge of the law it prices (the *exact* profiles) onto the
strictly positive laws of finite expected charge (`CountableSkeleton.bijOn_chart`).

Witness grammars guard the hypotheses (`Witness/`), and a layer of general mathematics — Perron–Frobenius, singularity
analysis, limit theorems, Brouwer — is stated in mathlib's namespaces (`Classical/`). The library is not a program
that prices a grammar: the charged operator, its fixed point and the chart are `noncomputable` over `ℝ`, and the
theorems say what a reference implementation may then compute. Some of them say that a solved charge is a computable
number, under hypotheses they name (`Countable/ComputablePricing`); these too are theorems and not programs, although
some of the finite codes they use, the codes of fractions for instance, can be evaluated in Lean.

**Our words, against the standard ones.** The library keeps the book's vocabulary; each term below is glossed
here and defined in [`docs/GLOSSARY.md`](docs/GLOSSARY.md).

| here | in standard terms |
|---|---|
| a **rule** `R`, its **productions** | a nonterminal and its alternatives (the rewrite rules with `R` on the left) |
| **skeleton** (`Skeleton V`) | the grammar's dependency hypergraph: terminals and the order of symbols forgotten, only which rules each production references and how often |
| **productive**; **the gate**; **preconditioned** at `s` | every rule derives a finite tree; the test that every rule is productive, asked of the grammar pruned to the rules the start reaches (what passes is a reduced grammar); pruned to the rules the start `s` reaches |
| **admissible grammar** (`Skeleton.IsAdmissibleGrammar`) | every rule is productive, every rule is reachable from the start `s`, and the charge is positive on every production reachable from `s` |
| **charge** `γ` | a cost per production |
| **share vector** `m` | the parameter vector: one positive number per production, summing to `n_R` on each rule |
| **solved charge** | a solution of the pricing equation, finite and positive at every rule; on a finite productive grammar, at a positive charge and a share vector, there is exactly one, the expected charge |
| **the chart**; **read off** | the parametrisation share vector → probability table, and its inverse (shares are the coordinates, so the chart runs the opposite way to a geometer's) |
| **law**, **rows**, **table** | an assignment of probabilities to productions; the **derivation law** is the distribution it induces on derivations |
| **safe** | proper, strictly positive, subcritical |
| **mean matrix** | Booth and Thompson's matrix of expected rule counts |
| **cyclic component**; **stays** and **exits** | a strongly connected component carrying a cycle; its recursive and its non-recursive productions |
| **census**; **discovery** | the number of derivations of each size; the growth of the number of distinct derivations drawn |
| **the sweep**; **Laps**, **the ramp** | generation aimed at long and varied derivations; its two policies |
| **drawing layer**; **draw law**; **labelled copy** (`LabeledCopy`, spelt the American way like every identifier) | sampling derivations of the grammar from a law on a copy carrying extra labels (a product with a finite automaton), the grammar itself untouched |
| **witness** | a small grammar that settles one fact: a theorem fails without one of its hypotheses, a bound is attained or approached, or a case occurs (the general layer's namespace is `Counterexample`) |
| a **fed** share vector; the **fit** | a closed share vector (zeros allowed where productivity still holds) under whose law every observation has positive mass, as an estimation round needs of its start (`Skeleton.IsFed`); the likelihood the law gives the observations; what an EM round maximises is another function, the expected complete-data fit `Q_m` |

**Start here: the running example.** A `Skeleton V` has six fields: the type of productions at each rule
(`Production`), its finiteness (`eFin`), that it is never empty (`nonempty`), how often each production references
each rule (`mult`), and a nonnegative surcharge per production (`cost`, `cost_nonneg`) that the step charge reads and
the general theory never does. The book's running grammar is `S → a | ⟨S⟩⟨S⟩`: one rule, which either stops with the
token `a` or calls itself twice. Entering it, discharging the hypothesis the chart needs, and instantiating the chart
bijection at the unit charge takes about twenty lines (`scripts/ReadmeExample.lean` holds the same lines under its
licence header; the check compares the two and compiles them):

```lean
import PricedGrammars.Pricing

open PricedGrammars

/-- `S → a | ⟨S⟩⟨S⟩`: the production `false` is `a` (no references), `true` is `⟨S⟩⟨S⟩`. -/
def S : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 2 else 0
  cost _ _ := 0            -- the step-charge surcharge; the general theory never reads it
  cost_nonneg _ _ := le_rfl

theorem S_productive : S.Productive := fun _ =>
  Skeleton.IsProductive.step false fun _ h => (h rfl).elim

example : Set.BijOn (S.chart S.unitCharge) {m | S.IsShareVector m}
    {Q | S.IsProperLaw Q ∧ S.IsPositiveLaw Q ∧ S.IsSubcriticalLaw Q} :=
  (ChargedChartBijection.chart_bijection S S_productive S.unitCharge
    (fun _ _ => one_pos)).1
```

At the unit charge and equal shares the expected charge of `S` is the golden ratio `(1 + √5)/2` — the expected
number of nodes of a derivation — and the pricing output is `P(⟨S⟩⟨S⟩) = (3 − √5)/4 ≈ 0.19`,
`P(a) = (1 + √5)/4 ≈ 0.81`; the library carries this grammar as `BranchingDivergence.treeSkeleton`
(`Estimation/BranchingDivergenceWitness`), with `BranchingDivergence.isNonnegFixedPoint_goldenSolvedCharge`
and `BranchingDivergence.output_true_eq`. The witness modules of `Witness/` are templates for entering a grammar
of one's own and proving it admissible: `Skeleton.IsAdmissibleGrammar` holds the three conditions in one hypothesis.

**Trust.** No `sorry`, no `axiom` declaration, no `native_decide`, and no axiom beyond `propext`, `Classical.choice`
and `Quot.sound`. `PricedGrammars/Audit.lean` lists the declarations of the library's index, and `Book/Audit.lean` the
theorems of the statement layer, as `#print axioms` commands, and both are checked by running them. The index leaves
out private declarations, so `scripts/EnvCheck.lean` reads the axioms of every declaration the compiler stored,
private ones included (see [`docs/VERIFICATION.md`](docs/VERIFICATION.md)).

**Where to read.** The hubs `PricedGrammars/<Folder>.lean` are the maps of their folders. The pages under
[`docs/`](docs/README.md): [`ARCHITECTURE.md`](docs/ARCHITECTURE.md) (the folders, the import picture, the shared
engines, conventions), [`MAIN_THEOREMS.md`](docs/MAIN_THEOREMS.md) (the two halves of the library and the headline
theorem of every subject, with its signature), [`DERIVATION_LAW.md`](docs/DERIVATION_LAW.md) (the construction of the
law on derivations), [`DRAWING_LAYER.md`](docs/DRAWING_LAYER.md) (draw laws, the labelled copy, parsing by theorem),
[`GLOSSARY.md`](docs/GLOSSARY.md) (every word of the docstrings with its Lean name),
[`DESIGN_DECISIONS.md`](docs/DESIGN_DECISIONS.md) (the one rule, where the formalisation departs from the obvious
reading, the relation to mathlib) and [`VERIFICATION.md`](docs/VERIFICATION.md) (the checks and how to run them).

## Using the library

```toml
[[require]]
name = "priced-grammars"
git = "https://github.com/reconditator/priced-grammars"
rev = "v1.0"
```

**One mathlib per build.** Lake resolves a single mathlib for the whole workspace, and this library is built and
checked against mathlib `v4.33.0` on `leanprover/lean4:v4.33.0`. A project that requires it must use the same
toolchain in `lean-toolchain` and the same mathlib (require mathlib at `rev = "v4.33.0"`, or let it come in through
this package); no other mathlib is tested.

**Names in mathlib's namespaces.** The general layer states its lemmas in mathlib's own namespaces (`Matrix`,
`Complex`, `ProbabilityTheory`, …) and a few at the root; a project that moves to a later mathlib may meet a name
clash and should pin the mathlib this library is built against.

**Import a hub or a module, not the roll-up.** `PricedGrammars.lean` imports all thirteen hubs and builds the
whole library; import the hub of the folder you need (`import PricedGrammars.Pricing`) or a single module
(`import PricedGrammars.Classical.NonnegMatrix.PerronSimplicity`). Importing a `Classical` module builds only
its closure, which contains no grammar code.

The commands run at the top of the repository.

| what | command |
|---|---|
| fetch prebuilt mathlib oleans | `lake exe cache get` |
| the library and the book's statements (the two default targets) | `lake build` |
| the library alone | `lake build PricedGrammars` |
| the general mathematics alone | `lake build PricedGrammars.Classical` |
| one module | `lake build PricedGrammars.Classical.NonnegMatrix.PerronSimplicity` |
| the axiom audit | `lake env lean lean/PricedGrammars/Audit.lean` |
| the statement layer and its axiom audit | `lake build Book`, then `lake env lean lean/Book/Audit.lean` |

## What is where

Thirteen folders under `PricedGrammars/`, each with a hub `PricedGrammars/<Folder>.lean` whose docstring is the
folder's map; `docs/ARCHITECTURE.md` gives the reading order and the import picture, `docs/MAIN_THEOREMS.md` the
headline theorem of each subject.

| folder | what it holds |
|---|---|
| `Skeleton/` | the grammar as its skeleton: rules, productions, references, derivations, productivity, the gate |
| `ChargedOperator/` | the charged operator and its fixed point, the solved charges |
| `Charge/` | charges, cost families and admissibility |
| `Pricing/` | share vectors, the chart and the pricing output; the laws a weight table names by normalising, and the convex domain of the log-weight tables that name one |
| `DerivationLaw/` | the law on derivations and what is measured on it: size, visitation, moments, entropy, census |
| `Solver/` | computing and certifying the solved charges: Newton–policy iteration, certificates |
| `Diversity/` | the Diversity family, the worked instance of a charge computed from the pricing of the components below |
| `Sweep/` | drawing ever longer and more varied derivations: Laps and the ramp |
| `Estimation/` | reading shares off data: estimators, EM and its rounds, split–merge, tuning |
| `StructureChange/` | acting on the skeleton: duplication, merge, lift, union, composition, constraints, masks; parsing |
| `Countable/` | the pricing theory on countable skeletons (rules of any type, countably many productions at a rule): solved charges, uniqueness, the chart on exact profiles, and the reading of a finite skeleton as a countable one |
| `Witness/` | the grammars that guard the hypotheses |
| `Classical/` | general mathematics, proved here, in mathlib's namespaces |

## Searching the library

`corpus/tree_index.txt` lists the declarations of `PricedGrammars` (private ones, recursors and the compiler's
internal ones left out), one tab-separated line each: kind, full name, module, full type — the type on one line, so a
search never straddles a wrapped statement. Three queries, run in `lean/`:

```sh
# the declarations of one module
awk -F'\t' '$3 == "PricedGrammars.Pricing.ChargedChartBijection" {print $1, $2}' corpus/tree_index.txt
# a fragment of a name, with its module
grep -P '^\w+\t[^\t]*perron' corpus/tree_index.txt | cut -f1-3
# theorems whose statement mentions admissible grammars
awk -F'\t' '$1 == "thm" && $4 ~ /IsAdmissibleGrammar/ {print $2 "\t" $3}' corpus/tree_index.txt
```

**Namespaces are not locators.** Theorems about `G : Skeleton V` sit in `PricedGrammars.Skeleton`
so that dot notation works, and that namespace spans every folder; a namespace named after a construction (`Laps`,
`CappedRamp`, `Condensation`, …) is likewise extended in many modules. To find where a declaration lives, read the
index's module column. A folder, its hub module and a declaration can share a name and mean different things:
`PricedGrammars.DerivationLaw` is a folder, its hub and a namespace of declarations spread over several
folders, and `PricedGrammars.StructureChange` is a folder, its hub and the structure of what a change
carries (in `StructureChange/CarriedTriple`); `open` acts on the namespace, `import` on the module.

## The statement layer — `Book/`

`Book/` is the book's statement layer: one Lean theorem per clause of the book, in eight files named by the numeral that begins the statements' labels, a subject and not a chapter of the printed book
(`Book/ChapterI.lean` … `Book/ChapterVII.lean` and `Book/ChapterIX.lean`, namespace `PricedGrammars.Book.Chapter<N>`).
Each theorem's docstring states the clause in words; each theorem is proved by a term that names declarations of
`PricedGrammars`, so it is the library's result assembled into the clause, and `#print axioms` on it audits the whole
chain. Each theorem's name says what the theorem proves, in the library's words: where a theorem
restates one theorem of the library it carries that theorem's name, with a word added where the bare name would
mislead or would repeat another statement's name (`isShareTransfer_chart_receiver_lt`), and a statement about a
witness grammar has a name that begins `witness_` and names the grammar
(`witness_doubleStayExitGraph_critical_limit`). The files also define the witness skeletons and abbreviations the
statements use.

The docstring head carries a key, such as E-I-39(a), and the same as a label, I.39(a), by which the docstrings cite the
statement. These are the statements' own labels, not numbers of the printed book, which numbers its results by their
place in its chapters; the complete book names the Lean theorem beside each result.
[`docs/BOOK_LABELS.md`](docs/BOOK_LABELS.md) is the table from the labels to the theorems. A `Reading:` paragraph says
how the binders encode the sentence; a `Widened:` paragraph says where the theorem is more general than its clause in
the usual setting of its subject (a hypothesis it does not use, a wider range, a fact it adds). The layer
imports the library and nothing imports the layer; `lake build Book` builds it; `Book/Audit.lean` is its axiom record
(one `#print axioms` per theorem), and `checks/check.sh` builds, audits and fences it with the library.

## The manuscript

The mathematics is presented in an accompanying book, *Stochastic Context-Free Grammars and the
Harmonic Mean*. The book's results are linked to this repository, those of a printed volume through its map, and
the statement layer above states them clause by clause. The labels, and the files of `Book/`, are numbered by subject, I to VII and IX
(VIII is not used); the printed book numbers its chapters 1 to 21. The subjects map to its chapters, up to a few statements that stand in another, and to the folders as follows.

| labels | chapters of the book | folders |
|---|---|---|
| I — Pricing | 1–3 | `Skeleton/`, `ChargedOperator/`, `Charge/`, `Pricing/` |
| II — Measurement | 4, 9 | `DerivationLaw/` |
| III — Computing the pricing | 5 | `Solver/` |
| IV — Charges from below | 6 | `Charge/ComponentSupplied/` (the route), `Diversity/` (the reference family) |
| V — The sweep | 12 | `Sweep/` (`Ramp/`, `Laps/`) |
| VI — Estimation and tuning | 10, 11 | `Estimation/` |
| VII — Structure | 7, 8, 13 | `StructureChange/` |
| IX — Countable skeletons | 14–21 | `Countable/` |

The witnesses of every subject are in `Witness/` or beside their theorems; the general mathematics the statements use
is in `Classical/`. Some objects sit in a folder other than their subject's, because the folder that first needs
them defines them:

- the shares `Skeleton.boltzmannShares`, which price a law making all derivations of one size equally likely, are
  defined in `DerivationLaw/Census/SizeTilt`;
- the laws proportional to a power of one law (`Skeleton.escortRows` are their rows) or to a product of powers of two
  (`Skeleton.geometricMixtureLaw`), of the statements labelled II, are in `Pricing/`, and so are the statements labelled VI
  about pricing at mixed shares, at shares moved toward equal shares and at shares given by a softmax;
- the automaton that counts the nodes of a derivation, whose states label the copy the ramp draws from (labels V),
  `Skeleton.nodeCounter`, is in `StructureChange/CounterAutomata`;
- the *cut skeleton* is the grammar with every reference that leaves a strongly connected component deleted; the flag
  choosing between a grammar and its cut skeleton, `Skeleton.cutIf`, is in `Charge/CutSkeletonChoice`;
- the charge of a production as the reciprocal of the product of a positive vector over its references to the components
  below, `Condensation.charge`, is in
  `Charge/ExportCharge`, and the solve at it on the cut skeleton, at equal shares, in `Pricing/Condensation`;
- the statement that no bounded certificate depth suffices for the solver (labels III),
  `ClusterFamilyWitness.exists_charged_bounded_depth_defeated`, is a witness, in
  `Witness/ChargedClusterFamilyWitness`;
- that the derivation law of a proper subcritical row assignment is a probability law,
  `Skeleton.isProbabilityMeasure_derivationMeasure`, is in `DerivationLaw/Moments/SizeExponentialMoment`.

## Relation to the literature

The related-work chapters of the book set the classical results beside its own statements and describe each work by
what it assumes and what it yields. The anchors a specialist will look for:

- Grenander (1967) read the derivations of a stochastic grammar as a branching process; Harris (1963) and Athreya
  and Ney (1972) are the standard references for the theory of the mean matrix, extinction and the limit laws, of
  which what is used here is proved in the library (`Classical/`) and read on the grammar (`DerivationLaw/`). Lyons,
  Pemantle and Peres (1995) and Kurtz, Lyons, Pemantle and Peres (1997) follow a size-biased line of descent, the spine;
  the charge-pointed law of `DerivationLaw/` follows a line to one marked node, with the bias set by the charge.
- Booth and Thompson (1973): a grammar is consistent when the spectral radius of its matrix of expected rule counts is
  below one. Here, for the case below one, finite expected charges, finite expected size, a supersolution, and one
  linear solve with a sign check are each equivalent to it (I.20 of the statement layer,
  `isSubcriticalLaw_iff_summable_chargePerNode_theory` in `Book/ChapterI.lean`), and every admissible pricing carries
  its own Collatz–Wielandt certificate (`Pricing/`, `ChargedOperator/`).
- Wetherell (1980): tightness, expected derivation length, and string against derivation probabilities; the
  expected charge at the unit charge is the expected derivation length. Hutchins (1972) and Soule (1974): the
  moments and the entropy of derivations from linear systems in the same matrix (`DerivationLaw/`).
- Chi and Geman (1998), Chi (1999): the tightness of the relative-frequency and EM estimates, which Chi (1999) shows
  subcritical. Here every estimate and every round is read as shares and priced by the chart, so its output is
  subcritical by the one mechanism (`Estimation/`).
- Chi (1999), Abney, McAllester and Pereira (1999), Smith and Johnson (2007): a weighted grammar with a finite
  partition function renormalised into a probabilistic one with the same law on derivations. Here the renormalised law
  of a strictly positive weight table on a productive grammar whose size-weighted total is finite at every rule is the
  pricing of exactly one share vector at every positive charge (`NamedLaw.door`, `Pricing/NamedLawDoor`), and a finite
  normaliser alone does not make a table subcritical (`NaturalDomainWitness.boundary_in_domain_witness`,
  `Witness/NaturalDomainWitness`: a finite normaliser and named rows of radius one).
- Nederhof and Satta (2008): the partition function as the least solution of a polynomial system, by iteration
  from zero; recovered, and bounded above by every supersolution (`DerivationLaw/`).
- Etessami and Yannakakis (2009), Esparza, Kiefer and Luttenberger (2010): Newton's method from below on monotone
  polynomial systems; the solver's Newton–policy iteration is its analogue from above on the rational harmonic
  operator, and from a supersolution it gains at least one bit per step (`Solver/`).

## Toolchain

The library is fixed to `leanprover/lean4:v4.33.0` with mathlib `v4.33.0`, and is not bumped for currency: a tagged
release is a fixed, reproducible, citable state, so the toolchain moves only when the mathematics needs it.

## Verification

```sh
bash lean/checks/check.sh        # build both targets, then the checks that take minutes
bash lean/checks/check.sh long   # lint, headers, imports, docstring names, duplicates, the checks of the hypotheses: about an hour
```

`PricedGrammars/Audit.lean` and `Book/Audit.lean` are the axiom records (one `#print axioms` per declaration of the
index and per theorem of the book's statements); `corpus/tree_index.txt` is the declaration index. All three are
generated from the built package by the scripts in `scripts/` and committed; the check regenerates them and fails on
any difference. [`docs/VERIFICATION.md`](docs/VERIFICATION.md) has the details and the reasons.

## How it was made

The Lean in this repository, the definitions, the statements, the proofs and this documentation, was written by Claude
(Anthropic's models, through Claude Code, 2026), and checked against the book by Claude sessions that had not written it.
