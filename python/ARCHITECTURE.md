# scfg — the Python reference implementation: architecture

This is the map of the code. It says what the package is, how a caller uses it, where every piece lives, and the
conventions every module follows. The specification is the book *Stochastic Context-Free Grammars and the Harmonic
Mean*, cited by its keys (I.10, V.D16; "Where this comes from" in `docs/GUIDE.md` says how to look one up, and how the
book, the Lean library `priced-grammars` and this package fit together), and the guarantees `docs/GUARANTEES.md`
lists. This file decides only how that specification is laid out in Python. A bare § here is a section of this file.

## 1. What the package is

The package is the reference implementation of the book's program. It turns a context-free grammar into
a stochastic grammar by *pricing*:
- a **charge** puts a positive number on every production;
- the **solved charges** `Γ̄` are the fixed point of the charged operator;
- a **share vector** `m` apportions each rule's solved charge among its productions;
- the probabilities `P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p))` are read off at the end, as output.

Every operation (solve, sweep, measure, estimate, change structure, tune) is an act on
(skeleton, charge, shares), followed by a re-solve.

Three things hold everywhere in the code:

1. **Probabilities are output only.** No public function installs a probability row. An outside table becomes a
   pricing only by IMPORT's test (`Grammar.import_probabilities`, I.31), which reads a SAFE table (a subcritical law,
   or a weighted grammar whose named law is one) exactly through the chart into a share vector, and refuses any other:
   the core never accepts an unsafe table. RECAST (`size_tilted.recast`, `Grammar.recast`, I.38) hands the caller the
   rows of a table's size-tilted reading at a size target with a report, installing nothing. The interface selects the
   path: recast then import asks for a grammar; a draw given the caller's weights (`Drawer.window_own_odds`) asks for
   the window — it reads the table through recast and import and hands back draws, and densities against the table.
   Several functions read a caller's own law and install nothing: `dial`, `phases`, `domain.classify`,
   `measure.law_visits` and the other `law_` readers of `measure`, `countable.CountableLaw`,
   `recursive.RecursiveChain`.
2. **Every guarantee is a test.** Each `G<n>` of `docs/GUARANTEES.md` that the code covers has a test in
   `tests/guarantees/` that checks it numerically, on the battery of grammar shapes where the clause allows and on
   named instances otherwise; a clause with no public entry is skipped with the reason. A reader can find the
   test for a claim by its number.
3. **Usage first.** The caller's surface is small, named in the program's vocabulary, and documented by example in
   `docs/GUIDE.md`, with `README.md` the front page. Internals are plain functions over numpy arrays, one concern per
   module.

**The drawing layer** (VII.D26; not one of the build layers L0–L5 of §6, which order imports). Everything that forms
charges and shares, prices, installs or estimates is the *pricing layer*. The *drawing layer* reads one pricing output
and draws derivations of the caller's grammar: it builds no grammar, installs no shares and edits no law. Its one
facade is `draw.Drawer` (`scfg/draw.py`), and its one read of a pricing output is `draw.pricing_rows`. Three drawers
sit behind it: the plain pricing output (`sample.py`); the ramp's stage draw (`sweep/topdown.py`: the base's rows
given the subtree's size class, below the start law); Laps (`sweep/laps/forced_law.py`, behind the facade
`sweep.laps.forced`: each exit rule with a positive count drawn from its stay row, the caller's row restricted to the
stays). Rejection by an automaton (`structure.rejection_sampler`) is a fourth, the conditional law given acceptance.
Each conditioned law is a *draw law* (VII.D26, `PricedGrammars.LabeledCopy.drawLaw`): a weight table on the rooted
labelled copy of the grammar (labels: size classes, counts and bits, automaton states) with a start law, drawn and
then forgotten. The labelled-copy door (VII.45(a); `PricedGrammars.LabeledCopy.door_liveRows` in
`PricedGrammars.StructureChange.LabeledCopyDoor`) makes the table's named law on the live part a proper, strictly
positive, subcritical pricing of the labelled copy at exactly one share vector, the *door share vector*; VII.46(a)–(c)
state that the stage law, the forced law and the conditional given acceptance are instances. The door share vector is
a theorem's object, never formed to draw and never handed back: no public method returns it, so nothing can take it
back in (§2a lists what enters a grammar, and how). The tests read it through the drawer's internal reader and check
it against `Drawer.oracle()` (copy by copy for the stage draw; CONSTRAIN's `Law()` for rejection; for Laps no shipped
function forms it, and the reader says so). Names, always qualified: the drawing layer, the pricing layer, the rooted
labelled copy, the live part, a weight table on the labelled copy, forgetting, the draw law, the start law, the
labelled-copy door, the door share vector, the stay row; a cut pricing's law read on `G` is the *cut law*, and either
arm's law (a plain pricing's output or a cut pricing's rows) the *priced law*.

Three more drawers (VII.D27, VII.48) go through the same facade with glue only. The *reach label*
(`draw.Reach`, `draw.ReachTables`): labels `pending k` / `done`, the caller's row restricted at a
pending node to the productions with a child that reaches the target, one such child carrying the
budget less one; its door share vector is VII.48(a)'s and is not formed. The *windows* (`draw.Window`):
  refused past the sweep's `max_memory` (4 GiB), a conditioned drawer's tables and a weighting's product past their own
  `max_memory` (4 GiB; `draw_conditioning.require_fold_room`, `WeightingProduct`), its frontier search past `max_frontier` (4096), its
tables (`structure/automaton_draw.py`: the state masses and the per-reference suffix laws of the fold, the
analogue of the stage draw's class tables; no product is built) or by rejection; door share vector
CONSTRAIN's `Law()` on the product. The *quota law* (`draw.Quota`): the stage draw's class tables at
the start law `q` (a `Member` at the class factor `q_k / p_k`, `Z = 1`), door share vector the stage
draw's; `Drawer.stratified` is `N` independent draws from it.

Conditions on the words (VII.D29, VII.53) are one more automaton, `structure.YieldAutomaton`, the yield
automaton of a token automaton: CONSTRAIN, rejection and the product take it as any automaton, and
`Drawer(pricing, yield_automaton)` (kind "words") draws its conditional law top-down over
`structure.YieldTables`; door share vector CONSTRAIN's `Law()` on the product.
The same condition at a second resolution is the span form (VII.D30, VII.55; `structure.span_form`):
the copies `(R, i, j)` of the pair-label kept set of the sentence automaton, built by `synchronised_skeleton`
and priced, like a constrained grammar, at the conditional rows read through the chart; its derivations,
forgotten, are the parses, and the visits of its copies are the constituent table. `parse_by_theorem`
reads it: k-best parses, surprisal, prefixes, and the counting bridge (the inside–outside identity) as the
count function `em` reads.

The operations of VII.D28 (VII.49–VII.51) and the package's own readings (the density, the complement, labelled draws,
coupled and antithetic pairs) are glue on the same facade. *Coverage* (`draw.Cover`, `Drawer.coverage`): the coverage
automaton `structure.Coverage` (a yes/no bit per rule, the OR as its fold; a set of rules is the product, the bits
side by side), a fold automaton drawn top-down over the fold tables or by rejection; cost `law.divergence()` = `−ln
P(occurs)`. The *regular mixture* (`draw.Mixture`, `Drawer.mixture`, law `draw.MixtureLaw`): any fold automaton
(`structure.NodeCounter` is one) at a factor on its accepting states, the fold tables' draw with the start law `∝ w(q)
P_𝒜(s, q)` (`start_law` of `FoldTables`), or rejection keeping a base draw with probability `w(q)/max w`; its oracle
is CONSTRAIN's product at `Law()` with the start row read off again by the chart. The *density reading*
`Drawer.log_density` / `density` on every kind (the reach label's fibre sum, `ReachTables.log_ratio`; Laps'
`ForcedLaw.log_mass`; the member's class ratio; `1/P(A)`; `w(q)/Σ w P_𝒜`), `importance` and `importance_weights`. *The
window at the caller's own odds* (`Drawer.window_own_odds(grammar, table, a, b, cap)`, VII.52; a draw given the
caller's weights: draws of the caller's grammar and densities against the caller's table; the drawer's `pricing`, and
other drawers of it, not offered) is the regular mixture (`draw.own_odds_window`) of the import of the table's recast
rows by the node counter at the factor `w(k) = x^{−k}` on the window's classes, kept as its logarithm
(`Mixture(log_factor=)`), `x` the recast's size tilt (`RecastReport.x`): the caller's own table restricted to the
sizes `[a, b]`, the same draw law at every `x` below the radius of convergence, the conditional given the size at `a =
b`. Readings: `Drawer.complement` (`structure.Complement`, by rejection), `labelled=True` on `draw`/`draws`
(`draw.Labelled`), `Drawer.paired` and `Drawer.antithetic` (`draw.Pairs`, one PCG64 stream per pair; `draw.Antithetic`
reflects `random` and `integers`).

## 2. How a caller uses it (the contract every module serves)

```python
import scfg

g = scfg.Grammar.from_text('''
    expr -> expr "+" term | term
    term -> "x" | "(" expr ")"     [cost=0.5]
''')                                   # first rule is the start (or `%start name`); quoted = token, bare = reference
# or from a file, g = scfg.Grammar.load("grammars/expr.json"), fuzzingbook JSON: {"<expr>": [["<expr>", "+", "<term>"], ...]}

p = g.price()                          # equal shares at the step charge: the equal-share pricing
p = g.price(charge=scfg.UnitCharge(), shares={"expr": [1.5, 0.5]})

p.solved_charge["expr"]              # Γ̄(expr)
p.probability("expr", 0)               # output of the pricing; never an input
print(p)                               # a readable table: rule, production, share, Γ̄(·), P

d = p.sample(seed=1)                   # one derivation
d.text, d.size, print(d.tree())
batch = p.sample(100, seed=1)

base  = g.unit_base()                  # a named base (V.D11, I.D18); g.flat_base(), DiversityBase()
sweep = scfg.Sweep(g, budget=0.01)     # base defaults to the unit base; budget is the repeat budget δ
for count, d in sweep.draws(seed=7):   # endless; the caller evaluates, stores and stops
    if count == 10:
        break
d = sweep.draw(5000, seed=7)           # stateless: the count is the whole state

p.entropy(), p.diversity(), p.expected_size(), p.visits(), p.collision_probability()
r = g.price(charge=scfg.UnitCharge())  # a second pricing, at the same charge
p.divergence(r)                        # two pricings on one skeleton
q = p.recharge({("term", 1): -0.7})    # an emphasis h: the charge becomes γ·e^h
q = scfg.mix(p, r, 0.3); q = p.shrink(0.2); q = p.temper(2.0); q = p.escort(2.0)

p2 = g.import_probabilities({"expr": [0.4, 0.6], "term": [0.5, 0.5]})   # exact; any other table: g.recast(table) first
corpus = p.sample(50, seed=2)
fit = scfg.estimate(g, corpus)         # shares from complete derivations, read off by the chart
fit.priced                             # every result record carries its pricing as `.priced`

change = p.mask(("term", 1))           # a one-grammar change is a method; it returns a Change
change.priced                          # the new priced grammar
change.undo()                          # the inverse, from the change's record
u = scfg.union(p, q, mixture=[0.3, 0.7])   # a change of two grammars is a function scfg.<verb>

scfg.enumerate(p, first=1000, count=100, order="canonical")
```

The rules of the surface:
- **Immutable values.** `Grammar`, `PricedGrammar`, `Derivation` and `Change` are frozen. Every operation
  returns a new value. The writes such a value still takes (while it is built, and the caches it fills on
  first read) go through `_frozen.set_frozen`, and nothing else calls `object.__setattr__`.
  An array a caller hands over is copied when it is kept, and the arrays a result holds are read-only. A NaN
  among a caller's numbers and a key that names nothing are refused, by name. Every such value can be pickled
  and deep-copied; a record that holds arrays compares by identity.
- **Names, not indices.** Callers address rules by name and productions by `(rule, i)`. Arrays and integer
  indices are internal. Every public map also exposes `.array` for numerical users.
- **Explicit randomness.** `seed=` takes an int or a `numpy.random.Generator`. No global RNG is touched.
- **Refusals are exceptions with reasons.** Every error the package raises on purpose is a `scfg.ScfgError` subclass
  (`GrammarError`, `NotProductive`, `UnknownName`, `InvalidArgument`, `WrongType`, `OutOfRange`, `Refused` with its
  kinds `Undecided`, `Unrepresentable`, `NotFormed` and `RefusedConditions`, `SolveFailed`), never a bare builtin
  (`tests/test_surface.py` scans for one). A refusal says what failed and where. A wrong kind of argument says what to
  pass where the call would otherwise be misread; elsewhere it may end in Python's own `TypeError`.
- **Methods are thin.** `p.entropy()` delegates to `scfg.measure.entropy(p)`. The class stays readable and the
  mathematics stays in its module.
- **Where an operation lives (the placement rule).** A change of ONE priced grammar is a method on
  `PricedGrammar` (`p.mask`, `p.constrain`, `p.exact_depth_limit`, `p.ramped`, `p.eliminate_units`, …;
  the class it delegates to is in `scfg.structure`). A change of TWO or more grammars is a function
  `scfg.<verb>` (`union`, `compose`, `product`, `mix`, `geometric_mix`). Every measurement lives in
  `scfg.measure`; the common ones are mirrored as methods (`p.entropy()`, `p.divergence(q)`,
  `p.acceptance_probability(a)`). A target is in `scfg.target`, `p.with_expected_size(n)` its
  one-line recipe.
- **One result convention.** Every record that carries a pricing exposes it as `.priced` (`Change`,
  `Estimate`, `ClosestLaw`, `EMRun`, a sweep `Stage`); every function or method that takes a
  `PricedGrammar` also takes such a record (`priced.priced_of`, `priced.accepts_records`).
- **One word, one meaning.** `start=` is always a rule name; `first=` / `count=` a position and how
  many; `shares=` a share policy or a share vector (read as `Given(...)`); `charge=` anything
  `charge.resolve` reads; `seed=` an int or a `numpy.random.Generator`.

## 2a. What the program hands back

Where the program measures and the caller selects, it hands something back instead of installing it. Every
hand-back returns (a) the object — rows, a count table, derivations, a charge, a share vector, a report —
(b) its report where there is one, and (c) says in its docstring WHICH TEST takes it back in.

Hand-backs re-enter only by a test of the boundary — a table by IMPORT's test (the chart), counts by the share
map (TARGET), shares as themselves, a charge by positivity — and are read only as what that test takes. The
caller's promise ("these were observed") is what earns an estimate's guarantees; the program does not check
provenance: counts from anywhere else earn that they are attained, plus any proved ascent clause.

- **IMPORT** (`Grammar.import_probabilities`: a safe table, read exactly through the chart): RECAST's rows
  (`size_tilted.recast`, `Grammar.recast`; report `RecastReport`).
- **TARGET** (`target.from_expected_counts`: a count table that conserves flow, through the share map): the
  tempered counts (`parse_by_theorem.tempered_counts`, the annealed round), the best-parse counts
  (`parse_by_theorem.best_parse_counts`, the Viterbi round: the share vector the plug-in gives the best parses,
  read as a condition the caller submits), the merge back's forgotten counts (`MergeReport.forgotten_counts`).
- **SHARES** (`with_shares`, `price(shares=…)`: a share vector, read as a given one): the share transfer
  (`PricedGrammar.share_transfer(p, q, δ)`: `δ` of `q`'s share moved to `p` in one rule, charges held, I.39);
  `Offer.candidate`
  (`estimation.em_extended.offer`, `offer_mixture`, `offer_partial`; `generalised_em` takes it so inside when
  the check passes); a mean shape's and a rung's own share vector (`MeanShape.shares`, `RungFixedPoint.shares`;
  `operator.mean_shape_operator`, `operator.rung_fixed_point`: the law `Q_x` they induce is read, never
  installed, and enters only as the share vector the chart reads off it).
- **CHARGE** (`price(charge=…)`: a positive charge, read as a fixed one): the inferred charge
  (`measure.inference.infer_charge`, `ChargeInference.charge`), the code-length charge
  (`measure.crossread.code_length_charge`, positive by construction), the implied charge
  (`priced.implied_charge`: the one charge that given values and shares solve, refused where none
  does).
- **ESTIMATE / EM** (`estimate`, `em` through a count function): nothing is handed back to them; they take
  observations the caller holds.
- **The plug-in** (`estimate` on a `Corpus`): derivations the caller observed, as observations. The program's own
  output does not go back through it: best parses go back through TARGET at `best_parse_counts`.
- **Nothing** (a measurement): the constituent table (`SpanForm.constituent_table`), the spread and the divergence
  bounds (`MergeReport`), the surprisal and perplexity (`parse_by_theorem.surprisal`), `Offer`'s verdict
  (`accepted`, `reason`), the annotation measure's divergence (`structure.annotation_measure`: it hands back no
  share vector; the law-keeping pricing is `annotate(values, shares=Law())`), every draw of a drawer, the sweep
  or Laps, the charge-pointed draw (`measure.draw_charge_pointed`, `pointed_mean`: draws and a mean read on them,
  nothing installed). No drawer hands back a door share vector.

Three more objects are neither hand-backs nor measurements. The **slice tilt** (`domain.slice_tilt`) and the
law at a radius (`measure.max_entropy_at_radius`) ENTER BY THE CHART: the program installs the share vector
the chart reads off the named law, as it does for the escort and the size tilt, and hands nothing back. The
**machine image** (`Drawer(pricing, weighting)`, kind "machine", `structure.Weighting`) is DRAWN: the drawing
layer draws `P·W/Z` over the weighted copy's trim part for the offered instances, installs nothing, and
hands back neither a law nor its door share vector; a caller's own weighting is read, not drawn.

The best parses themselves (`parse_by_theorem.best_parses`) are data the caller may use; the program's route
back for them is TARGET through `best_parse_counts`. A function that hands back names its test in one line of
its docstring and points here.

## 3. Layout

```
./
  README.md              the front page: what the package is, installing it, one example, what is certified, the limits
  ARCHITECTURE.md        this file
  LICENSE, NOTICE        Apache 2.0; the third-party notice for the four ANTLR grammars
  CITATION.cff, CHANGELOG.md
  requirements-lock.txt  the tested environment, pinned, for every supported Python
  MANIFEST.in            what the source archive holds beside the package: the tests and all they read
  docs/
    BOOK_LABELS.tsv      every label of the book's registry: the key this package cites, kind, status, the number
                         and the volume the book prints it under, title, Lean names
    BOOK_ITEMS.tsv       the items printed under one clause letter, each with its printed number and Lean name
    GUARANTEES.md        the guarantees, G1 onward
    GUIDE.md             the manual; every public name in an example that runs (tests/test_readme.py)
    SCALE.md             the timings, the memory and the limits
  pyproject.toml         numpy, scipy, threadpoolctl (one math thread on the certification path);
                         pytest and pytest-xdist for tests (`slow` and `timing` markers, deselected by
                         default; `tests/conftest.py` gives each xdist worker one math thread)
  scfg/
    __init__.py          the public names, grouped by layer, loaded on first use (PEP 562): `import scfg`
                         is cheap; `from scfg import X`, `dir(scfg)`, `help(scfg)` work as usual
    errors.py            ScfgError and its subclasses (GrammarError, NotProductive, UnknownName,
                         InvalidArgument, WrongType, OutOfRange, Refused, Undecided, Unrepresentable,
                         NotFormed, SolveFailed; StallWarning)
    _frozen.py           set_frozen: the one writer of an immutable value's fields (while it is built, and
                         the caches it fills on first read); read_only: a caller's array as an array nobody
                         can write; the pickling of read-only mappings
  L0 production.py       Ref, ProductionContent, Production: the parts of a production
     maps.py             NamedArray, ProductionMap and their log forms (LogNamedArray, LogProductionMap):
                         read-only maps by name / (rule, i), with `.array` (and `.log`)
     graph.py            reachability, productivity, condensation, component kinds, the cut references (CSR)
     grammar.py          Grammar: construction, the gate, preconditioning; the references C
                         kept sparse (CSR), dense views within DENSE_LIMIT
     parse.py            text (BNF-like; `` `spaced name` `` for a rule name that is not an identifier) and
                         fuzzingbook-JSON readers and writers (`<X>` is a reference iff rule X exists;
                         `<{...}>` is a token)
     charge.py           ChargeFamily / DataCharge / ComponentCharge, StepCharge, UnitCharge, PricingBelow;
                         resolve -> Resolved (with .band); require_data (the one cut-pricing refusal);
                         same_family; ChargeBand (a supplied charge's certified interval, III.18(d))
     positivity_condition.py  check_family: the positivity condition, locality and the invariance clauses,
                         checked numerically
     certify.py          the one finiteness certificate, checked under outward rounding: FinitenessCertificate, certify_radius,
                         verify; outward-rounded matrix–vector bounds; ConvergenceBracket / bisect_convergence (radii
                         and abscissae of convergence located on certified verdicts only)
     linear.py           the linear half of the engine: the mean matrix (sparse), the resolvent solves
                         (I − M)⁻¹ block by block over the condensation (neumann bottom-up, visitation
                         top-down, expected size with its sign check), the spectral radius as a maximum over
                         components (perron, component_radius: inverse iteration between two Collatz–Wielandt
                         bounds, an eigenvalue where it does not settle); component_row_sums (a linear component's row sums, I.25(a)); the shared
                         constants (MAX_DOUBLINGS, MATCH, SIZE_LIMIT, DENSE_BLOCK)
     systems.py          the one engine for systems on a skeleton (re-exports `linear`): least solutions of
                         positive polynomial systems in logs, Newton per component, infinite/critical
                         detection, every verdict certified (LeastSolution: brackets, Jacobian radius);
                         the polynomial and its Jacobian; cheapest; the pieces of the cut skeleton; log_row_sum;
                         solve_component (one cyclic component's least solution with its certificates, also
                         read by Laps' pair and powered sums)
     polycert.py         the certificates of one cyclic component's least solution: supersolution,
                         subsolution below it, the certified ascent and its growth vector; decisive and
                         is_positive (read by `systems`' verdicts)
     operator.py         the charged operator Φ of one system (global_system: the whole grammar's
                         System), its tangent, the Newton–policy step,
                         the supersolution test and the structural bound; Φ under outward rounding and the
                         checked sub- and supersolution tests; remainder and error_source (III.D5); the
                         mean-shape operator and the rungs (mean_shape_operator, MeanShape, rung_fixed_point,
                         RungFixedPoint; I.D17, I.17: Bajraktarević and Lehmer means)
     logsolve.py         one component's fixed point in logarithms, anchored rule by rule (charges past a double);
                         its operator under outward rounding
     solve.py            the fixed point Γ̄: bottom-up by component (cut for a component family), Newton;
                         the bounds; the checked bracket Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi of every solve, assembled bottom-up
                         over the condensation (lazy, on first read); epochs (SolveResult.epochs, epochs_arg);
                         re-exports `operator`, `solve_bracket` and `solve_calculus`, keeping every import path
     solve_bracket.py    the checked bracket ends of one system (I.11: lower_bracket, upper_bracket, scaled by
                         the factors concavity certifies or along the tangent direction; their log twins); the
                         band's bracket (band_bracket, band_of, band_systems; III.18(d))
     solve_calculus.py   readings at a solved fixed point: the warm start of a share step (ShareStep,
                         share_step, tangent_margin; III.19(e), III.19(e)′); sensitivity (dΓ̄ along a change of
                         charge and shares, III.20); rate_constant (υ_min, III.D8); output_at, OutputReading (the
                         output law at unnormalised shares, I.12)
     bracket.py          what the bracket encloses: the row bounds (II.34(c)), the affine checks of the
                         visitation and the means, the visit-weighted ends and the row ends of II.44
     finishing.py        finishing probabilities of a proper law in the complement form e = 1 − q (keeps
                         digits near q = 1); the law conditioned on finishing, in logs (the named law of Q
                         with normaliser q)
     dial.py             the dial (G105): a caller's law read at every share scale — the discounted expected charge,
                         the chart at a share scale and its read-off, the family of a law, the thinned skeleton,
                         Perron vectors, the size-biased production law, the wall shares and the two ends of the
                         path (I.D22–I.D25, I.43, I.44, VI.37(a)); reads, installs nothing
     phases.py           a caller's proper law read in every phase (G105): its phase and finishing (I.42, I.45), its
                         generations and depth tail in complement form, the laws given a node at depth n through the
                         law conditioned on finishing, the critical and supercritical limit readings (I.47, I.49–I.55); reads only, installs nothing; finishing.complement_iterate is
                         the tree iteration in complement form
     countable.py        countable grammars from a finite description (keys IX.*; G109, G117, G121, G126, G130,
                         G132–G134): a start rule and a function giving the productions of any rule
                         (CountableGrammar, CountableLaw; the chain and the one-counter constructors, IX.D7,
                         IX.D9), read through the ball of rules within n references (IX.12(a)): the solved charge's
                         two ends (IX.98(a), IX.121(a)), the rule truncations, the rule cut at a rule with infinitely
                         many productions (InfiniteRow: its kept productions, the tail stop's charge, the lower end,
                         the renormalised cut, IX.D52, IX.145, IX.12(d)), a read law's finishing probability and
                         expected charge from below (IX.110(a), IX.109(a)), the fold onto finitely many classes
                         (IX.81(a), IX.113), the linear one-counter test (IX.118), the local rate from below
                         (IX.42(a), IX.69(a)); every result carries its clause and the status of each hypothesis;
                         reads only, installs nothing; its systems are `operator.System` and `logsolve.LogSystem`,
                         never `Grammar`
     recursive.py        recursive programs at finitely many vertices (G135): routines with
                         ordinary vertices (rows read, never installed), outlets and calls (RecursiveChain,
                         IX.D37); the vertex skeleton, the skeleton at every outlet and the outcome skeleton as
                         grammars (IX.D38, IX.D49, IX.D39); a share profile priced on one of them by the solver and
                         what IX.141, IX.143 state of it, the chart's profile of given rows (IX.143(c), (f)); the
                         readings of the program's own rows: returning, reward, conditioned on returning (IX.127),
                         the outcome probabilities and the program conditioned on its outlet (IX.128)
     named.py            the named-law install through the chart (I.D21, I.35): a weight table's normaliser (certified
                         least solution), its rows, the size verdict (a checked post-fixed point at x > 1,
                         else the chart's Collatz–Wielandt vector), the shares the chart reads off it; zero weights
                         read on the support skeleton
     domain.py           the natural domain (II.53): the facade of the two pieces below, re-exporting them and
                         keeping every import path; its docstring holds the mathematics
     domain_point.py     points (II.53(a)–(c)): a log-weight table's tree total and where it lies
                         (outside, interior, boundary, the face at −∞; DomainPoint, classify, the exact boundary
                         route), the gauge (rule potentials, the normal form); the tables' readers
     domain_line.py      lines (II.53(d)): the line theorem (line_exit, LineExit, LineEnd), the slice tilt
                         (installed by the chart), the four instances as lines (as_line)
     size_tilted.py      the size-tilted reading (I.38): a table's live preconditioned support, the named law of
                         xω, the radius of convergence (radius_bracket), the expected size, the least size, the
                         parameter x(L) at a size target;
                         RECAST (recast, RecastReport: the reading's rows and what changed, nothing installed);
                         RECAST's report read against its target at a charge (RecastReport.move_to_target →
                         TargetMove: the shares at the target's expected charges, the move per production, the
                         excess per rule, the divergence ledger; II.58; nothing installed)
     chart.py            share vectors, per_production / per_rule readers, the chart's reading off,
                         in logs (`read_off`); IMPORT: the exact import of a safe table (its report ImportReport), any other refused naming
                         recast and the window; the readings law / frequencies / weights of I.D16; re-exports `finishing`
     certificate.py      Certificate, certify: spectral radius and its bound, residual, supersolution, stopping rule;
                         the bracket, the row bounds, subcriticality checked on the upper rows; depth_test
                         (DepthTest: the depth-K test's frame, III.D10, III.13, III.14)
     priced.py           PricedGrammar: PRICE, IMPORT's constructor, thin delegating methods (with_shares,
                         share_transfer: a share transfer between two productions of one rule at the charges
                         held, I.39; recharge); priced_of; implied_charge (the charge that given values
                         and shares solve, I.15(b))
     derivation.py       Derivation: tree, tokens, text, size, accumulated charge; assemble (from a preorder)
     draw.py             the drawing layer's facade: Drawer (plain, stage, Laps, rejection, reach, window,
                         quota, coverage, mixture, the window at the caller's own odds (window_own_odds,
                         VII.52; any automaton as its event), the finite-machine weighting's image (kind
                         "machine", Drawer.machine; the offered instances only, VII.56); draw, draws,
                         stratified, law, density, importance,
                         complement, paired, antithetic, the test oracle on request), ReachTables,
                         pricing_rows (the one read of a pricing output), count_generator (the run-level seed
                         rule); re-exports the two pieces below, keeping every import path
     draw_conditioning.py the values a Drawer takes as `on=` and the laws it hands back: ConditionalLaw, Reach /
                         ReachLaw, Window, Quota / quota_member (VII.D27), Cover, Mixture / MixtureLaw (VII.D28)
     draw_readings.py    Labelled (a draw with its labels), Antithetic, Pairs (coupled draws on one stream)
     sample.py           drawing derivations from a priced grammar; whole_number (count checks)
     cut.py              the cut pricing: effective charge, pieces, the re-chart (I.D14, II.27); the cut
                         arm's readers: count_charge, the closed face (face_log_law, price_face; IV.20(d));
                         band_row_bounds, supplied_charge_error (the rows at a supplied charge's band)
  L1 counting/           exact-size tables: size_strata.py (SizeStrata: one recursion in the exact, log and
                         min-plus semirings; counting_sequence), sums.py (least-fixed-point sums, largest sizes),
                         tail.py (Tail: the tilt bound and the difference form), tables.py (SizeTables:
                         counting sequence, size law, collision size strata, heavy_mass), blocks.py (BlockTables: the
                         size strata in blocks of equal mass); `scfg.counting` re-exports every name
     flat.py             counting series, singular point, the flat law; is_flat (uniform within every size: rows
                         that telescope, or one_derivation_per_size)
     bases.py            the Base interface and the named bases, with the guide for choosing one:
                         UnitBase (the default for a bare grammar), FlatBase, DiversityBase; as_priced;
                         stall_guard (StallGuard: V.24(l)'s floor (1 − (δ+c)/(1 − 1/e))·m_P(L_c) and
                         floor/L_c, the flat base's StallWarning); short_size, tail_mean (V.24(l), (l4)),
                         floor_coefficient, default_short_share, checked_short_share
                         (the short share refused outside V.24(l)'s range; read by a sweep's stage floor),
                         STALL_BUDGET
     structure/automaton.py          Automaton, NodeCounter, HeightAutomaton, SizeWindow; ProductAutomaton,
                                     ReadOn / read_on (constraints compose, VII.D25, VII.44); FoldAutomaton,
                                     ProductionCounter, HeightWindow (VII.D27's windows), Coverage (VII.D28),
                                     Complement (the complement reading); subset_automaton /
                                     SubsetAutomaton (determinisation, VII.53); ForbiddenChildren (productions
                                     forbidden at given references, VII.D10, VII.25(g))
     structure/automaton_draw.py     FoldTables: a fold automaton's conditional law drawn top-down (the
                                     window, coverage and mixture drawers; state masses, solved in logarithms, and per-reference fold
                                     laws, no product; a weighted start law for the regular mixture); StateMasses:
                                     the state masses of any automaton on CONSTRAIN's product (the regular mixture
                                     by rejection)
     structure/state_masses.py       StateSystem (the state masses of an automaton under a law as one positive
                                     polynomial system, solved in logarithms by `systems.certified_least_solution`),
                                     choose (a draw by logarithmic weights); read by automaton_draw and yield_automaton
     structure/yield_automaton.py    TokenAutomaton (sentence, prefix, token_window, from_dfa), YieldAutomaton
                                     (VII.D29: the effect of a subtree's yield on the token automaton; reachable_effects,
                                     reachable_effect_count; every regular condition on the words, VII.53), YieldTables
                                     (its conditional law drawn top-down: state masses over the live effects,
                                     per-body suffix tables, no product); `_body`, a production's body in a
                                     body table (shared with span_form, yield_cycles, parse_by_theorem)
     structure/automaton_product.py  synchronised_skeleton, the ONE synchronised construction (VII.D24):
                                     product_skeleton (the bare product of a grammar and an automaton, over
                                     attainable states), the depth copies and the grammar product are its
                                     callers; Product (forget / lift / restricted), memory_estimate, require_room
     sweep/              clock (the stage clock), inputs (the base, budget, clock, count and seed the three
                         sweeps read alike), finite (the number of derivations and the largest and least
                         sizes, read rule by rule), family (classes and members), staleness (the exact and
                         collision measures, V.D13(c), each read in floats as a bracket, with V.31(c)'s
                         occupancy bound, RepeatReport.occupancy_lower), cost (order_one_gap, OrderOneGap,
                         RigidComponent, a rigid component: V.24(k)'s gap criterion), root
                         (monotone_root, the one root finder), ramp (the ramp and its stationarity
                         check, the least repeat, the strength with its bracket; re-exports root, kappa
                         and certificate), kappa (the ramp's density-ratio bound over the measure,
                         as the truncation certificate reads it: the cap e^{λΛ}, κ_𝒥 read one-sidedly, the size bound κ°_𝒥),
                         certificate (the truncation certificate of V.D16: κ^run_j, ς^c_𝒥, gap_𝒥),
                         frontier (the least qualifying 𝒥), topdown (per-rule class tables; the
                         stage law drawn top-down from every base, its door share vector formed only for
                         the tests and the recorded draw),
                         counter (the materialised skeleton, for checking only), sweep (Sweep with
                         measure= and max_blocks=, Sweep.classes, Stage with expected_size and size_floor,
                         SizeFloor),
                         enumeration (EnumerationSweep: the derivations in order, by position)
     sweep/laps/       Laps (no size read; the caller's law, every cyclic component made to take a drawn
                         minimum of forced stays at its exit rules, exit-free rules passing the count): forced (the
                         facade, re-exporting the six pieces and keeping every import path; its docstring holds
                         the mathematics: the forced law as the SUM over decorations on count towers with one
                         linear system per count on the exit-free rules, closed forms per exit rule on a
                         no-choice component), forced_skeleton (Ranges, skeleton: the skeleton's tables, each
                         component's parts and plan, the pads, the exit-free systems, the cycle sums;
                         CLOSED_FORMS), forced_law (ForcedLaw: the labelled generator of V.D20 and the forced law —
                         log_mass, log_mass_bracket, log_masses_bracket), forced_pairs (the pair skeleton's
                         collision masses), forced_one_law (the expected nodes, the bound W), forced_powered (the
                         decorated powered sum of V.43(d)), forced_constants (the constants of V.39(a), V.39(a)′,
                         V.40′, V.43(e)′: ForcedStayFactors, largest_exit_stay, DensityBound),
                         collision (CollisionMeasure, Reading, pair_mass: the certified collision reading of the run),
                         head (heavy_head, heavy_head_forced: the heaviest derivations by best-first search under the
                         sum-over-labels bound, capped by head_cap and walk_cap; unite, the cumulative head;
                         HeadExactMeasure: the head's repeats counted exactly, the tail by collisions, its bracket outward-rounded from
                         head_mass_bracket (HeadExactMeasure.head_bracket), the head given
                         per reading; at a pending entry into a no-choice component the walk's bound is its closed-form
                         largest derivation mass), laps (Laps with reaches_a_cyclic_component, Stage: the search of V.D24 from stage 0 —
                         the collision reading steers, the head-exact reading certifies at a refreshed head; L steps
                         geometric like w's; the pace rule on the gap a step can move, history pairs excluded; the
                         caps and the hold keeping the best setting read; budget=None with a node cap is the
                         cost mode: steps by fall per node under the cap, the setting of least reading taken, `met` left
                         None)
     enumeration/        canonical.py (Canonical: the canonical order, rank / unrank, uniform of one size), kbest.py
                         (ProbabilityOrder: the probability order with its terminating, memory- and
                         time-bounded search; least_probability), lazy.py (its lazy sorted lists and cursors); the function
                         `enumerate`
  L2 measure/            common (shared readings), visitation (law_visits: the one visitation at any proper
                         law; pointed_label_law, uniform_node_label_law, generation_counts), moments (cumulants
                         of every order), entropy (row_family and its readings), powered (systems and
                         collisions; cross_collision, cross_collision_bracket), counting_sequence (pressure, discovery
                         exponent, equipartition_interval, EquipartitionInterval, component pressures and
                         dominant components, legendre_entropy_interval, LegendreEntropyInterval (the entropy
                         h(β), the Legendre transform of the pressure), critical_order; the same objects at a proper
                         law: law_pressure, law_pressure_bracket, law_discovery_exponent, law_left_intercept,
                         law_support, II.D8, II.59; re-exports the three
                         below, keeping every import path), counting_function (counting_function,
                         discovery_bounds), radii (component_radii, stay_exponent_bound, pressure_bounds), spans
                         (component_spans, occupied_residues), divergence, crossread, inference (charge
                         inference), maxent (max_entropy; re-exports maxent_radius), maxent_radius
                         (max_entropy_at_radius, RadiusCertificate), siblings,
                         chains (measure/chains.py: the bottleneck charge bt_γ, the node bound N_G and the bottleneck
                         bounds, II.D26, II.60; the discounted mean matrix M^γ_𝔱 and the tail of the dearest chain
                         of calls at a pricing or a caller's law, I.56; readings only, nothing installed),
                         stage_certificate (V.19's cert_Q(x) from the bracket rows, rounded to the safe side),
                         spine (the spine of a charge-pointed derivation, II.51, II.52: its kernel, occupation,
                         stopping law, depth law; draw_charge_pointed and pointed_mean draw only),
                         fringe (the fringe decomposition, II.4: a statistic summed over the subtrees at the nodes of one rule
                         has expectation visits times its mean; the caller supplies the per-rule means), coverage
                         (avoidance masses, use probabilities, covering times, II.50), images (discovery for
                         forgotten images, II.54), strings (the string law's entropy and divergence, bounded
                         ambiguity and string-law checks, VII.57), normal_bound (VI.46: the Kolmogorov distance of a
                         corpus total to the normal law bounded before any draw; NormalBound), image_laws (VII.D34,
                         VII.60: the image law under an automaton, the closest law with a given image law or one
                         event in an interval; ClosestImageLaw; readings, nothing installed) — one formula family per module
  L3 moves/              inputs (the readers of a grammar, a number, an array of numbers: a wrong kind is
                         refused with what to pass), frame (one skeleton, one charge; the share-source readers _target_shares,
                         _closed_vector), mixing (mix with charges=, assembly, shrink, shrink_margin,
                         shrink_bound; re-exports ceiling, keeping every import path), ceiling (witness_share:
                         III.D11's depth-lowering witness share, the margin of a shrink toward a base, VI.26(b);
                         selection_bound, ceiling_bound: I.D15, III.15; charge_ceiling: κ(G, m)), softmax (temper), laws
                         (escort, escort_certificate / EscortCertificate, geometric mixture, size_tilt),
                         gradient (first and second order: statistic_gradient, fisher_metric, charge_hessian,
                         moment_hessian, jacobian_conditioning; emphasis_gradient, null_emphasis), tune (tune,
                         TuneRun: Levenberg–Marquardt, Gauss–Newton and Newton steps in share logits, VI.21,
                         VI.22, VI.28), likelihood (the count log-likelihood's gradient in share logits by one
                         adjoint solve, its chain rule through a model, VI.42; the witness pivots and the Jacobian
                         determinants of the chart, the expected uses and their composite, VI.D19, VI.44)
     estimation/         corpus (Corpus, counts), sharemap (flow check, count system, share map),
                         estimators (PlugIn / Pooled / WithPrior; PseudoShares, VI.D6; re-exports asymptotics),
                         asymptotics (fisher_information, limit_covariance, VI.6, VI.7), front (Estimate, `estimate`), em (EM,
                         the count functions CountFunction / OriginalSkeletonCounts), em_extended (the MAP round; Q_m and the rounds
                         offered with its check; the partial round in shares; local_round), split_merge (split–merge
                         training in shares, VI.35: refined_shares, the uniform refinement as shares, its
                         closed form at the carried charge; fibre_counts / FibreCounts, the count function of fibre
                         observations, the posterior over the copies by inside–outside sums on each tree's fixed
                         shape; merge_back, mixture_merge, merge_back_from_data with their MergeReport: agreement,
                         the spread of the copies, the excess over the merge back, the fits), corners (the visit box
                         Box, visit_box; the corner operators' outward readings), enclosure (share_enclosure),
                         decision (certified decisions; Decision.share_lower / share_upper; corner_operators;
                         re-exports corners and enclosure, keeping every import path)
     target/             expect (Expect conditions; Condition, one of them), counts (expected-count targets;
                         from_frequencies), charges (solved-charge targets: solved_charge_targets,
                         ChargeTargets, the per-rule interval check of VI.29), problem (the count-condition
                         problem and its linear programs), newton (Newton on the count function), uses (the
                         closest expected uses), closest (ClosestLaw, count_conditions; the duality gap,
                         duality_gap / DualityGap, VI.31(h)), certificate (the refusal certificate and the
                         peel of forced zeros, VI.31(j); RefusedConditions, the refusal that carries the chain),
                         linear_objective (the linear program of a linear objective of the expected uses under
                         count conditions: value, vertex, anchored optimum; LinearObjectiveReading, VI.41)
  L4 structure/          change.py (StructureChange, Change, Chain, Steps, Skeleton: the shared act;
                         Change.applied_to, the priced grammar a change was applied to; its altered rules;
                         re-exports the two pieces next, keeping every import path), emphasis.py (Emphasis,
                         emphasis_along, recharge_emphasis: a change's emphasis), derivation_maps.py (node_of,
                         mapped: a derivation map run on its own stack, own_derivation, forward_table,
                         relabel_forward / relabel_back: a change's derivation maps forward / back; carry_corpus),
                         policy.py (SharePolicy, Keep, Law, Equal, Given; share_policy), and one module per
                         change: mask (Mask, Unmask), duplicate (Duplicate, Split, Annotate, Forget;
                         annotation_measure, AnnotationMeasure; forgotten_rows, copy_totals: FORGET's agreement
                         test, the one test), refinement (Refinement: a refinement and its forgetting map, VI.D18,
                         built from a duplication or annotation (`of`) or a rule map (`by_rules`, forgetting some
                         values); the uniform refinement spread_rows, fibre_totals, copy_rows, agreement, forget;
                         no pricing), merge (Merge, Unmerge), lift (Lift, Block;
                         lift_divergence_bounds, LiftDivergence, segmentation_count, selection_radius: the
                         selection bound ρ_sel, VII.40′(a), the ρ(M) it bounds being spectral_radius()), factor,
                         group, inline (Inline, Uninline, eliminate_units), union (Union, Select, Compose, Cut;
                         VII.28(d)'s cells: summand_divergence, the union's −ln ν_i; context_law,
                         context_divergence, ContextDivergence, the composition's context laws and their
                         divergence), product (GrammarProduct),
                         constrain (Constrain, ReinstateConstraint, acceptance_probability,
                         rejection_sampler), depth (DepthLimit, ramped, exact_depth_limit), reinstate
                         (Reinstate), span_form (SpanForm, span_form, span_skeleton: the span form of a
                         sentence, the pair-label kept set of its token automaton built by synchronised_skeleton and
                         priced at CONSTRAIN's conditional rows through the chart; marked constituents, the
                         constituent table, the counting bridge; VII.D30, VII.55),
                         weighting (WeightingProduct: the finite-machine weighting's product and its
                         forgotten image, VII.D31, VII.56; a reading, drawn by the drawer for the offered
                         instances only through WeightingProduct.draw / oracle; re-exports weighting_machine),
                         weighting_machine (Weighting: the machine, its run weight and every instance), yield_cycles (yield_neutral_cycles, nullable_rules: VII.57(e)),
                         primitives (Add, Graft, Reroot, Word: the primitive skeleton operations of VII.D2);
                         in mask also Restrict / ReinstateRestriction, in lift budget_ceiling, expand, embed,
                         in factor binarize, in constrain expected_rejection_cost
     parse_by_theorem.py thin instances on a sentence (VII.54): k_best_parses (ENUMERATE's probability order on
                         the span grammar, forgotten), surprisal, perplexity, recognised, viable,
                         next_token_odds, completions; the counting bridge as the program's own E-step:
                         constrained_counts, AutomatonCounts, sentence_counts (count functions for `em`);
                         parse_surprisal, parse_entropy, chain_rule, parse_count (VII.57)
  L5 families/           charge families beyond the step charge: diversity.py (the extension, Chapter 6: the
                         charge, its readings; ledger, DiversityLedger: IV.4; re-exports the piece next, keeping
                         every import path), diversity_certified.py (certified_exports, CertifiedExports: its
                         certified band, IV.21; tightening_iterations, IV.21(d), IV.21(d)′)
  tests/
    grammars.py          the battery: one grammar per shape that matters (acyclic, linear, branching, mixed)
    measure_oracle.py,   independent oracles shared by the unit tests (the enumerated law; the structure
    structure_oracle.py  changes' derivations by size)
    test_<module>.py     unit tests, one file per module or subpackage
                         (test_structure_mask.py, test_measure_entropy.py, ...), plus test_layers.py (the
                         import rule), test_surface.py (the caller's surface), test_readme.py (every block of
                         README.md and docs/GUIDE.md runs), test_memory.py, test_scale.py, test_real_grammars.py and
                         test_sweep_bases.py (the sweep from every base: the oracle matrix on the
                         battery, the real grammars slow)
    guarantees/          test_gNN_<topic>.py: one or more files for each guarantee that the package
                         covers, written independently, with their own oracles
                         (oracle.py, l1oracle.py, l4oracle.py, ...)
    witnesses/           W_<label>.py: the book's witness grammars, with the exact values the Lean
                         witnesses state
  examples/              sweep_tour.py, a short tour; and three long measurements, each with a quick command in its
                         docstring: timings.py, the tables of docs/SCALE.md; laps.py, Laps on its own terms (one CSV row per stage, and the `--extras`
                         tables), and scale_check.py, the size-ladder diagnosis harness (time, peak memory, growth
                         exponents, profiles)
  tools/antlr2cfg.py     converts the parser rules of an ANTLR4 grammar into the JSON form `Grammar.load` reads
  grammars/              small example grammars, named in its README.md; real/ holds C, Java, PL/SQL and Python 3.14 converted from
                         their ANTLR4 sources (antlr/, with SOURCES.md and the licences)
```

A module is split by concern, not by length: the long ones hold one concern each (`priced.py`: one thin method per
operation of the surface; `solve.py`: the fixed point and its bounds; `sweep/staleness.py`: three routes over one set
of class quantities; `countable.py`: every reading of one finite description). A subpackage exists only where one
concern needs several modules (`counting/`, `sweep/`, `measure/`, `moves/`, `estimation/`, `enumeration/`, `target/`,
`structure/`, `families/`). A subpackage never shares its name with a function (`scfg.estimate` and `scfg.enumerate`
are functions; their packages are `estimation` and `enumeration`), while a module may share its name with the one
function it is about: `scfg.measure.entropy` is then the function, and `from scfg.measure.entropy import …` still
reaches the module. A module that splits keeps its public names importable from where they were
(`scfg.counting.SizeTables`, `scfg.systems.visitation`, `scfg.solve.tangent`): the old module stays as the facade and
re-exports its pieces (`solve`, `domain`, `draw`, `measure.counting_sequence`, `measure.maxent`,
`estimation.decision`, `estimation.estimators`, `moves.mixing`, `structure.change`, `structure.weighting`,
`families.diversity`, `sweep.laps.forced`).

The import rule runs downward only. First come `_frozen`, `errors`, `production`, `maps`, `graph` and `linear`, then
`grammar`, then `charge`, `parse`, `systems` (with `dial` at the same rank, 4), `operator` and `logsolve`; then
`solve` (above its pieces `solve_bracket` and `solve_calculus`), `bracket`, `finishing` and `named` (`finishing`
imports `named` inside a function), then `countable` (rank 5: it imports `certify`, `errors`, `logsolve`, `operator`
and `solve_bracket`, and builds no `Grammar`), then `size_tilted` (it reads the unit base's expected size through
`priced`, and RECAST the table readers of `chart`, imported inside functions), then `chart` and `certificate` (with
`phases` at the same rank, 6), then `recursive` (rank 7: it imports `finishing`, `linear`, `named` and `phases`, and
writes a program's vertex skeleton as a `Grammar`), then `priced`. Everything else sits above those. `priced.py`
imports the measurement and operation modules lazily, inside its thin methods, and `scfg/__init__.py` loads its names
on first use, so `import scfg` stays cheap (about 10 ms; the first `Grammar` brings numpy and scipy). A test,
`tests/test_layers.py`, enforces this: it lists every module by layer with its rank in the import order.

## 4. Data model

- **Grammar.** A start rule name and an ordered tuple of `Production`s grouped by rule. Each production has
  `rule`, `index` (its position within the rule), `body` (a tuple of `str` tokens and `Ref` references),
  `cost` (≥ 0, its data for the step charge) and an optional `label`.
  - Cached numerical views: `n_R`; the reference-count matrix `C[p, S] = c_p(S)`; `prod_rule[p]`; the
    condensation. The references are held as CSR matrices (`C_sparse`, `C_cut_sparse`); a grammar within
    `DENSE_LIMIT` (productions × rules ≤ 4e6) also holds the dense `C`, `C_cut`, and a larger one (a
    product skeleton) builds them only when asked. Operators on a large grammar's path read
    `grammar.references(cut)`, which is the dense array or the sparse matrix.
  - Construction runs the gate. An undefined reference is a `GrammarError`. Unreachable rules are pruned
    and listed in `g.pruned`. An unproductive rule is `NotProductive`.
  - So every `Grammar` value is admissible. Structure changes build through the same constructor and pass
    the same gate.
- **Charge.** A family is an object with `resolve(grammar) -> Resolved` (`StepCharge`: `1 + cost`;
  `UnitCharge`: `1`; a component family: solved once at its frozen share vector — equal shares unless
  it names another, `ComponentCharge.frozen_shares` — on the cut and frozen). A fixed
  positive charge (an array or a mapping) is accepted wherever a charge is. `charge.resolve(spec,
  grammar)` is the one reader of a charge specification; `Resolved(values, cut, family)` is what every
  operator prices with. `solve.py` keeps the hook for a component family: it solves components bottom-up
  and asks the family for a component's charge given the solution below.
- **Shares.** Positive, summing to `n_R` per rule. Accepted as `{rule: [m…]}`, as `{(rule, i): m}` or as an
  array. They are validated with a message naming the rule. A pricing moves to other shares only by a
  re-solve: `with_shares` (a whole vector) or `share_transfer(p, q, δ)` (`m_p + δ`, `m_q − δ`, `0 < δ < m_q`, the
  rest and the charge held; I.39).
- **PricedGrammar.** It holds (grammar, charge γ, shares m) and the solved `Γ̄`, `Γ̄(·)` and `P`. It is built only
  by `Grammar.price`, `import_probabilities`, the operations and the bases. It is never built from
  probabilities.
- **Derivation.** A production plus a tuple of child derivations. `size` is the number of production
  applications (nodes), not of tokens.
- **Reports.** Frozen records of what an operation did, beside its result: `ImportReport` (IMPORT's, as
  `PricedGrammar.imported`: the reading, masked and pruned, the residual, `share_error`), `RecastReport`
  (RECAST's, beside the rows), `ChargeTargets` (a solved-charge target's per-rule check, `attainable`,
  `failing`, `member`), `DualityGap` (a share vector checked against count conditions at multipliers,
  VI.31(h)). The inputs a target reads are values too: a `Condition` is `Expect` compared with a bound.
  A refusal that carries its proof is an exception, not a record: `RefusedConditions.chain`.

## 4a. Interfaces: the chapters' contracts as Python types

Where the book states a contract that many objects meet, the code has one abstract interface (`abc.ABC`
or `typing.Protocol`). Concrete objects implement it, and the operators are written ONCE against it, never
per implementation. This follows the book: an operator is stated against the contract, not against a
family (I.D4, I.8(b)). Each interface lives in the module of its concern and is exported publicly, so a
caller can bring their own implementation.

| interface | module | contract | implementations |
|---|---|---|---|
| `ChargeFamily` | `charge.py` | the family contract, I.D4, I.8 | `StepCharge`, `UnitCharge`; L5: `DiversityCharge` |
| `DataCharge(ChargeFamily)` | `charge.py` | a charge read from each production's own content | `StepCharge`, `UnitCharge` |
| `ComponentCharge(ChargeFamily)` | `charge.py` | the extension: reads the pricing below a component | L5: `DiversityCharge` |
| `Base` | `bases.py` (L1) | a recipe for a base, recomputed on any skeleton (V.D11) | `UnitBase` (the package's default for a bare grammar), `FlatBase`, `DiversityBase` (IV.D5; a cut base); a user's own law enters by IMPORT and is passed as a `PricedGrammar` |
| `Automaton` | `structure/automaton.py` | a deterministic bottom-up automaton over productions with its declared finite state set (CONSTRAIN, VII.D10, VII.25) | `NodeCounter` (the sweep's), `HeightAutomaton`, `SizeWindow`, `ProductionCounter`, `HeightWindow`, `Coverage`, `Complement`, `SubsetAutomaton`, `ForbiddenChildren`, caller-supplied |
| `StructureChange` | `structure/change.py` | a skeleton change with its record, inverse and keep rule (VII.D23) | `Mask`, `Unmask`, `Duplicate`, `Split`, `Annotate`, `Forget`, `Merge`, `Unmerge`, `Lift`, `Factor`, `Group`, `Inline`, `Uninline`, `Union`, `Select`, `Compose`, `Cut`, `GrammarProduct`, `Constrain`, `DepthLimit`, `Reinstate`, `ReinstateConstraint`, `Restrict`, `ReinstateRestriction`, the primitives `Add`, `Graft`, `Reroot` and a `Word` of them, `Steps` (a chain of changes; `eliminate_units` returns one) |
| `SharePolicy` | `structure/policy.py` | the shares handed across a change (G78) | `Keep`, `Law`, `Equal`, `Given` |
| `ShareEstimator` | `estimation/estimators.py` (L3) | counts → a share vector; consistency of `PlugIn`, `WithPrior` and one EM round on complete counts is one statement, the continuity of `share_map ∘ count_system` at the expected uses (VI.4′(e)); `PlugIn` and `Pooled` also on a weighted corpus under VI.3(d)'s two conditions; `WithPrior` unweighted only | `PlugIn` (default), `Pooled`, `WithPrior` |
| `RowEnclosure` | `bracket.py` | a visit-weighted row reading known within ends read from the row bounds of a bracket (II.44(b)); `visit_weighted` is the one operator | `SignedRowMean`, `UnitRow`, `RowEntropy`, `DrawingDivergence`, `ReferenceDivergence`, `RowSpread`, `RowCoSpread`, caller-supplied |
| `CountFunction` | `estimation/em.py` (L3) | EM's count function (the E-step): expected counts under the current pricing (VI.9) | any callable; `OriginalSkeletonCounts` (counts on the original skeleton): `complete_counts`; `parse_by_theorem.AutomatonCounts`, `SentenceCounts`; `estimation.split_merge.FibreCounts` (fibre observations of a refinement, VI.35(c)) |

How the contracts are carried by the types:

- **`DataCharge`.** It defines one method, `of(content) -> float`. The method receives a
  `ProductionContent(tokens, cost, label, ref_count)` and nothing else: no rule name, no position, no referenced
  names. Charging a grammar maps `of` over the productions. Several clauses of the contract then hold by
  construction:
  - locality, naming invariance and merge invariance;
  - the *carried* charge at a structure change, since a copy has its original's content.
  The remaining clause, the positivity condition, is checked when a family is registered:
  `positivity_condition.check_family(family, grammars)` (`scfg.check_family`) verifies it, and for any family
  also tests the clauses a family proves at registration (I.D4, I.8(b)): locality (a new start above
  and an unrelated sibling component change no original charge; `PositivityConditionReport.localities_tested`), and
  merge and naming invariance, numerically on the battery.
- **`ComponentCharge`.** It defines `of_component(grammar, component, below) -> values`, where `below` is a
  `PricingBelow` restricted to the sub-skeleton strictly below the component (its rules, productions, charge,
  shares and solved charges; nothing else is visible). Such a family prices the *cut* skeleton (references
  leaving a component deleted, I.D14, I.26(b)): its charge is solved once at the family's own frozen
  share vector (`frozen_shares`, I.D4; `𝟙` by default, the Diversity family's by IV.D5) and frozen
  (`ComponentCharge.resolve`, which returns `Resolved(..., cut=True)`), and the pricing is drawn on the
  full grammar (`scfg.cut`). The solver calls it bottom-up. Its charge at a structure change is
  *re-based*: a new base is solved on the new skeleton.
  A family may certify an interval of the charge it supplies (`supply_band`, a `charge.ChargeBand`,
  III.18(d)); the Diversity family does (IV.21, `families.certified_exports`, `CertifiedExports`). The
  band rides with the frozen charge (`Resolved.band`, `SolveResult.charge_band`) through share moves,
  re-charges and faces, and the cut bracket and the certificate read it (`solve_bracket.band_bracket`,
  `band_of`, `band_systems`, `cut.band_row_bounds`, `cut.supplied_charge_error`,
  `Certificate.charge_certified`, `charge_error`, `row_error_factor`).
- **`resolve` and the cut.** `price`, `Base.build`, `CounterSkeleton.build`, `StructureChange.apply` and IMPORT call
  `charge.resolve` and price the `Resolved` it returns; none tests a family's type. A family's `law_at_change`
  (`"carried"` / `"re-based"`) and `cut` are fixed by the interface it implements; `StructureChange.apply` reads
  `law_at_change` into `Change.charging` (`"fixed"` for a carried fixed charge). Estimation reads a cut pricing by the
  cut arm, IV.20(d): counts and flow on `G`, the count system and the share map on `G_cut` (`cut.count_charge` gives
  the charge per component scale and the flag; `sharemap.count_system(..., cut=True)`), the pooled estimator's charge
  over pieces, the prior's and EM's expected uses of the cut law; the certified decision's corner operators on `G_cut`
  (VI.12), the decision's import entering as the share vector the chart of `G_cut` reads off at the frozen charge of
  `G` (VI.13(i)); expected-count targets and count conditions read back through the chart of `G_cut` (VI.24(f),
  VI.31); solved-charge targets name `Γ̄^cut` (VI.29(a)–(c) at their cut arm, `cut = true`), and their member closest
  to a base is VI.31(f)'s cut arm (at `cut = true`). A closed share vector with zeros at a cut pricing is a closed
  face, not a structure change: `cut.price_face` keeps the frozen charge on the support (IV.20(d)). An operation that
  needs a data charge (cross-reading's second charge, the graded counting sequence, `flat_law`, `max_entropy`) calls
  `charge.require_data`, the one refusal at a cut pricing, with the clause it lacks.
- **`StructureChange`.**
  - A concrete change implements:
    - `skeleton(grammar) -> Skeleton(grammar, record, correspondence)`: the new grammar (built through
      `Grammar`, so gated), the record and, per new production, the positions of the old productions it
      comes from (VII.D16);
    - `inverse(record) -> StructureChange`;
    - optionally `keep(old, skeleton) -> array`, its keep rule before row rescaling (default: carried
      along the correspondence, a new production at one), or `log_keep(old, skeleton)`, the same rule in
      logarithms (None: read `keep`);
    - optionally `carried_law(old, skeleton)` / `carried_log_law(old, skeleton)`: the old law carried as
      rows on the new grammar, which `Law()` reads off by the chart (None: no law vector, `no_law`
      the reason); `carried_log_law_at(old, skeleton, charge)` where that law reads the charge in force,
      handed as a `charge.Resolved` (the union's start row);
    - optionally `priced_record(record, old)` (what only the priced grammar knows), `fixed_charge(old,
      skeleton)` (a fixed charge carried; NaN where `new_charge` must give it), `charge_plan(priced,
      skeleton, new_charge)` (the charge specification and its law at the change: the family, or a fixed
      charge keeping `cut`) and `settle(result, old, skeleton, shares)` (a last share choice on the
      priced result); `onto(result)` (whether the forward map, an injection, reaches every derivation),
      `several_inputs()` (the further priced grammars a change holds) and `forward_options` (the keywords
      its `forward_map` takes).
  - The base class supplies the shared act once:
    - charge the new grammar by the family (`charge.resolve` on the new grammar: carried or re-based);
    - pick the shares by the `SharePolicy`;
    - re-solve, warm-started from the carried solved charges;
    - return a `Change` holding the result and the record.
  - Every subclass carries `recorded`: the full Lean name(s) of the `RecordedChange` instance it is, or
    whose inverse it is (VII.D23); `tests/test_structure_recorded.py` checks they resolve and runs the
    KEEP round trip per class. `Steps` (the composite, `RecordedChange.comp`) hands KEEP and LAW to every
    step — at LAW the composite offers the second leg's law vector taken at the first's and a LAW round
    trip on each leg returns the shares (`RecordedChange.compLaw`, `compLaw_roundTrip_law`, VII.42′) —
    and applies `Equal()` / `Given(...)` at the last step only, the steps before it at KEEP (VII.D23).
- **Named laws.** Every law named by a formula (the normalised law of a weighted grammar) — the escort,
  the geometric mixture, the max-entropy law, the flat law and base, the conditionings of a structure
  change, the finishing law — enters through `named.install_named_law` (`priced.install_named_law` at a pricing's
  own charge, which may be a cut one held in logs) and is installed only as the shares read off it (I.35).
- **Lean citations.** Docstrings cite the Lean by full name (`PricedGrammars.…`); visit-weighted readings cite
  `PricedGrammars.LawVisitation.statMean_eq_sum_visits` and its additive instances, the powered, two-law and charged
  counting sequence systems their tree-total instances (`PricedGrammars.TreeSystem.poweredSum_eq_treeTotal`,
  `PricedGrammars.TreeSystem.twoLawPoweredSum_eq_treeTotal`, `PricedGrammars.TreeSystem.chargeCensus_eq_treeTotal`,
  …). `tests/test_lean_citations.py` checks every Lean-shaped backticked token of two or more dotted components in
  `scfg/`, `README.md`, `docs/GUIDE.md` and this file (`tests/lean_index.py`: a full name, or the dotted suffix of
  exactly one entry of the tree index; Python names are told apart from the source), and `test_named.py` and
  `test_structure_recorded.py` do the same on the files they own.
- **`Automaton`.** CONSTRAIN takes any `Automaton`; every automaton declares its finite state set `states` (abstract,
  VII.D10), which KEEP reads exactly (`q(p) = |𝒬|^r`); an automaton whose `states` is missing or misses a state it
  reaches is refused. The sweep's counter skeleton is CONSTRAIN by `NodeCounter(𝒥)`, so the sweep and the structure
  layer share one product construction. Every construction that multiplies the grammar (CONSTRAIN, the depth
  unrolling, PRODUCT, the counter skeleton) estimates its size and memory first
  (`structure.automaton_product.require_room`, `memory_estimate`) and is refused with the numbers past
  `max_productions` / `max_memory` (default 4 GiB); a `MemoryError` while building or pricing is turned into the same
  refusal. The sweep never builds its counter skeleton: `sweep.topdown.ClassTables` holds, per frontier, the class
  masses and solved charges per rule and the capped split tables per production; a draw takes the root's class from
  the pricing output of the start row's shares and each copy below from the base's conditional rows given the class
  (the output there by the chart identity; forming those rows' shares first would be building the skeleton), and a
  recorded draw forms the share and output of every copy it takes, from every base: the charge on the counter classes
  is the base's own lifted by copying (a cut base's frozen charge copied, never re-based; V.30(a), (c)), read in
  logarithms; the materialised skeleton (`sweep.counter`) is the test oracle only. Two constraints compose (VII.44,
  VII.44(c)): `ProductAutomaton(A, B)` is the product automaton, and `Constrain(B)` applied to the `Change` of a
  constraint by `A` reads `B` on the constrained grammar (`read_on`), so CONSTRAIN twice is CONSTRAIN by the product
  up to renaming below the fresh roots. `PricedGrammar.constrain` does the same on the priced grammar of a constraint
  made by either route (`PricedGrammar.constrain` or `Constrain.apply`: each records, by the skeleton's identity, the
  product it was read from); `literal=True` reads the automaton literally.
- **`Base`.** Defines `build(grammar, charge) -> PricedGrammar`. A grammar at one of the program's own bases
  is handed that base recomputed on the new skeleton by calling `build` again. The sweep takes a
  `Base` or a `PricedGrammar`. The book names no default base: which base a bare grammar
  gets is an implementation choice, the unit base, made in `bases.as_priced` (the sweep, the
  probability order) and `target.count_conditions`; Laps, handed a bare grammar, prices it at the Diversity base
  (`sweep.laps`). The module docstring of `bases.py` is the
  caller's guide: what each base is, how it behaves on the real grammars (measured), its speed and
  the guarantees that speak about it. `DiversityBase` is a cut base, swept like every other
  (`Sweep(g, base=DiversityBase())`): the stage law reads the base's cut law, and its door share vector
  is the one at the frozen charge copied onto the counter classes (a theorem, never formed to draw).

Measurements are plain functions, not an interface: each one is a single formula over (m, Γ̄, Γ̄(·)).

## 5. Numerics and honesty

**Techniques.** The reference scale is thousands of rules, so every system is solved one strongly connected component
at a time over the condensation, with sparse matrices.
- **Component by component.** Every system over the rules — the fixed point `Γ̄`, visitation and every other
  `(I − M)` solve, the chart's reading off, finishing probabilities, powered systems and pressures, size tables, count
  systems, spectral radii — is solved bottom-up (or top-down, for visitation-like systems) over the condensation,
  one strongly connected component at a time, with what is below (or above) it held fixed. A spectral radius is a
  maximum over components. No method assembles and factors one whole-grammar system when the condensation splits
  it.
- **Sparse.** Reference counts, mean matrices and every linear system are `scipy.sparse`; a dense array of size
  rules × rules or productions × rules is never allocated on a hot path (a grammar keeps dense views of its
  references only within `grammar.DENSE_LIMIT`, productions × rules ≤ 4e6). Within one component the solver
  uses a dense solve up to `linear.DENSE_BLOCK` (500) rules and sparse LU beyond, never a dense inverse; a
  block's spectral radius is read by an inverse iteration on the sparse block (`certify.inverse_iteration`), whose two
  bounds say how close it is, and by an eigensolver only where that does not settle. (Measured
  single-threaded: SuperLU overtakes the dense solve from about 230 rows on a block of two
  entries per row, but moving the 200–500 band to it changed a certified verdict on java.json to
  `Undecided`, so the band stays dense.)
- **One math thread on the certification path.** The certification kernels (`certify.certify_radius`,
  `verify`, `perron`, `linear.resolvent_solve`, `linear.spectral_radius`, `systems.solve_component`) run
  with one BLAS/LAPACK thread whatever the environment (`certify.one_math_thread`, through
  `threadpoolctl`; `certify.MATH_THREADS`, an implementation choice): a threaded dense solve rounds
  differently per thread count, and a verdict at the edge of rounding followed it. A verdict is a
  function of its inputs and the installed libraries, not of `OMP_NUM_THREADS`.
- **Logarithms where the floats run out.** A probability can lie far below the smallest double (a rule with a large
  cost, a product skeleton's copies, a stage law's saturated class), and the charge of a family that reads the
  solution below (IV.D6) can be `e^{−10^16}`. So: the pricing keeps the logarithms of its output beside the floats
  (`LogProductionMap`, `.log`); the chart's reading off and the operations that name a law read and install shares in
  logs (`chart.log_read_off`, and `priced.log_read_off` where the charge itself is held in logs; LAW, `max_entropy`;
  the stage draw's door share vector for the tests); least solutions are solved in logs
  (`systems.log_least_solution`); a component's fixed point at charges past a double is solved in logs *anchored* rule
  by rule, each sum formed from differences of logs (`logsolve.py`); size tables and their tails are logs
  (`counting/`), and the sweep's class masses and staleness are read in logs.
- **Memory is a hard limit, and every limit refuses with its numbers.** A construction that multiplies the
  grammar estimates its size first and is refused with `Refused` naming the count, the rules and the
  estimate before allocating: `product_skeleton` (CONSTRAIN, the counter skeleton) past `max_productions`
  (one million) or `max_memory` (4 GiB), and through the same `require_room` the depth unrolling and
  PRODUCT; a `MemoryError` met while building is turned into that refusal. The sweep's class tables are
  refused past the sweep's `max_memory` (4 GiB), its frontier search past `max_frontier` (4096), its
  materialised skeletons released least-recently-used within `max_memory` (`counter.SkeletonCache`). The
  probability order's lists are counted against `max_memory` (4 GiB), its search against `max_size`
  and the optional wall clock `max_seconds`.
- **Excessive work must show.** `examples/scale_check.py` times every public operation on a size ladder up to
  10,000 rules (synthetic grammars mixing long chains of components with large linear and branching cycles)
  and on the real grammars of `grammars/real/` (C, Java, PL/SQL with 5,208 rules, Python 3.14), fits growth
  exponents and profiles anything growing faster than the problem warrants; `tests/test_scale.py` (slow)
  and `tests/test_real_grammars.py` keep the reach from regressing. `docs/SCALE.md` records the
  measured times, which `examples/timings.py` measures again.

- Floats are numpy float64. Exact integer arithmetic is used where counts can be exact (exact-size
  tables). Where the book names a certificate (subcriticality bound, supersolution, stopping rule),
  the code computes it and reports it. It does not claim more than the floats show.
- **Certified answers (outward rounding).** Every finite/infinite verdict of the package — subcriticality of
  a pricing (I.13(c)) and of an imported law or count system (the sign check I.20(a)), the convergence
  of every least solution (counting series, powered and two-law systems, the charge-graded counting sequence, the
  escort's and the maximum-entropy law's sums), the component radii of the divergence criterion and
  the divergence-order bound, the selection radius of charge inference, the corner matrices of the
  certified decision (VI.13(i)) — rests on a COLLATZ–WIELANDT VECTOR verified under outward rounding
  (`certify.py`: a-priori error bounds of the float operations, then `nextafter` outward; the box
  `ENTRY_ERROR = 2^-47` around every stored entry). Linear: `u > 0`, `Bu ≤ c u`, `c < 1`
  (`Matrix.spectralRadius_le_of_mulVec_le`), or `v > 0` on a component, `Bv ≥ g v`, `g > 1`
  (`Matrix.le_spectralRadius_of_le_mulVec`). A Perron candidate spanning more than
  `certify.RESCALE_SPREAD` (1e8) on which neither check passes is recomputed after a diagonal
  rescaling (`certify.rescaled_perron`, at most `RESCALE_ROUNDS` = 3): only the candidate changes,
  never the check. Polynomial (`polycert.py`): a checked supersolution
  (`PricedGrammars.DerivationLaw.weightedTreeStar_le_of_postfixed`) for "finite", a certified ascent from below
  with a growth vector for "infinite" (`PricedGrammars.TreeSystem.exists_treeTotal_eq_top_of_one_lt_componentRadius`
  gives an infinite total at some rule of the component; the spread to the rules reaching it is
  `polycert.py`'s own argument; the "finite" side is also `PricedGrammars.TreeSystem.treeTotal_le_ofReal_of_postfixed`).
  Neither checking is `Undecided` (a `Refused`), raised with the numbers: the program never guesses.
- **The bracket and its enclosures (II.44).** Every solve returns a CHECKED subsolution and supersolution `Γ̄^lo ≤ Γ̄
  ≤ Γ̄^hi` of the exact fixed point (`solve.py` assembles it per component, the lower system priced in at `Γ̄^lo`
  below and the upper at `Γ̄^hi`; `solve_bracket.py` checks each end: from the solved `Γ̄` scaled by the factor
  concavity certifies, or along the tangent direction `(I − D̃_W)^{-1} 1` when the charges are negligible beside `Γ̄`,
  and accepted only when `Φ` under outward rounding confirms it). The bracket is lazy: computed on its first read (the
  certificate, a bracket reader) and cached, so a pricing nobody checks does not pay for it. From it `bracket.py`
  reads the row bounds of II.34(c) (bounds on the output, never installed rows) and encloses every visit-weighted
  functional of II.44 for the exact law: the visitation between checked affine vectors of the two transposed systems,
  the means at every rule likewise, the row ends of each instance, and II.44(b)'s ends. At a Diversity cut pricing
  (`Certificate.charge_certified == "band"`) `bracket.row_bounds` returns the band's rows (`cut.band_row_bounds`), so
  every II.44 enclosure (`visits_bracket`, `expected_size_bracket`, `entropy_bracket`, ...) bounds the law at the
  EXACT supplied charge `γ_D`, as the certificate's `bracket` / `output_lo` / `output_hi` do; with `charge_certified
  == "stored"` both bound the stored charge's law. `Certificate.subcriticality` is checked on the upper rows. The
  readers are `measure.*_bracket`; a check the floats cannot make is `Undecided`. The stage certificate
  (`measure.stage_certificate`, V.19(a′)) reads the same row bounds: size strata arrays from the lower rows rounded
  down and from the upper rows rounded up, in logs, and a scan over the tuples rounded to the safe side.
- **Boundaries by supersolution.** "Is β above the escort's abscissa of convergence", "is θ
  an admissible multiplier", "is x below the singular point" are decided at the point itself: a checked
  supersolution of the powered/counting system there with its Jacobian's radius checked below one
  (or `1 − CRITICAL_SLACK`), II.38(b), I.30(a). Boundaries located by bisection (pressure, discovery exponent,
  divergence order, singular point) bisect on certified verdicts only (`certify.bisect_convergence`); an
  undecided probe is stepped around, never read as a side.
- **Reported bounds.** IMPORT reports `share_error`, a certified bound on the imported
  shares' relative error from the residual of the solve for the solved charges (III.7(v)); EM checks after every
  round that the fit did not fall (VI.9(c)) when its count function can read the fit (`log_fit`;
  `CompleteCounts` does), within `FIT_TOLERANCE = 1e-9` relatively.
- **Countable descriptions report their hypotheses.** `countable` (a grammar with countably many rules held as a
  finite description) returns every claim with its clause and the status of each hypothesis: checked on the rows read,
  promised by the caller (`PRODUCTIVE`, `IRREDUCIBLE`, `POSITIVE`, `CAN_FINISH`), the description's contract (a
  declared charge floor, share scale or terminal bound), failed, or unknown. A hypothesis over every rule of an
  infinite description is never reported as checked: productivity is not either, a promise that the rows read show
  false is refused, and an upper end of `∞` at depth `n` says the rule was not shown productive within `n` references.
  Numbers given exactly are checked in exact arithmetic; the iterates are certified under outward rounding.
- **The cost.** A polynomial system's verdict needs `(1 − ρ)² ≳` its rounding (a supersolution
  must beat the curvature), and the rounding of a system held in logs grows with the size of its
  logarithms (hundreds on the real grammars), so near a boundary a band of parameters is `Undecided`:
  about `1e-8` relative on the battery, `1e-9`–`1e-5` on the real grammars (the singular point of
  python.json: certified bracket `[0.32793535613, 0.32793580196]`). A boundary located in such a band is
  reported as the bracket's midpoint (or, for the discovery exponent, its certified-infinite end), so
  it is off by up to the band's width. A linear verdict within about
  `1e-13` of `ρ = 1` is likewise `Undecided`.
- **Laps counts, it does not copy.** Its stage law is a draw law: the image, under forgetting the labels, of the
  decorated rows on the decorated skeleton (V.D20, VII.46(b)), whose door share vector is V.37(a)'s, a theorem's
  object never formed — not the caller's law conditioned on an event (V.39(b)'s witness concentrates a mass of 0.9
  where the base's heaviest is 0.5). Row by row: the caller's rows; at a forced stay (an exit rule with a positive
  count) the stay row, the caller's row restricted to the stays and renormalised (the caller's ratios kept; an
  exit-free rule keeps its row and passes the count); on a labelled node above the cyclic components the caller's row
  restricted to its component-reaching productions. No share is edited, and the decorated skeleton that names the law
  (one copy of a rule per remaining count) is never built: the generator carries one integer per open node inside a
  cyclic component, and every reading sums over the decorations of a derivation by a recursion over the counts
  (`sweep/laps/forced.py` and its pieces). Positivity is relaxed and stated: a stage law gives zero mass to the
  derivations below its minimums (and, with the switch on, to the ones that meet no cyclic component); the measure's
  clauses are per derivation and hold with zeros, so the certificate stands on the measure, not on positivity. No
  floor is read and no draw is rejected (a forced stay draws the stay row at an exit rule, not a rejected draw); a
  grammar without a reachable cyclic component draws the caller's law with its reading reported.
- A module's docstring names the book's statements and the guarantees it implements, and says plainly what it
  leaves out (`## Scope`).
- Vocabulary follows the book: charge, solved charge, solved charge through a
  production, expected charge (a law's mean), shares, pricing output, emphasis, base, budget. "Weight" is never a word for a
  charge or a share. It has its usual meanings: the weights of an imported weighted grammar (I.D16) and of a table of
  log-weights (`scfg.domain`), of a weighted corpus (`omega`), of a finite machine (`scfg.Weighting`) and of the weight
  table on the labelled copy (§1), and a mean weighted by the visits.

## 6. Build order (layers)

Each layer is a vertical slice a caller can use when it lands. Its guarantee tests land with it.

| layer | modules | the caller can… | guarantees tested |
|---|---|---|---|
| L0 core | _frozen, errors, production, maps, graph, grammar, parse, charge, positivity_condition, certify, linear, polycert, systems, dial, operator, logsolve, solve (with solve_bracket, solve_calculus), bracket, finishing, named, phases, countable, recursive, size_tilted, domain (with domain_point, domain_line), chart, certificate, priced, derivation, draw (with draw_conditioning, draw_readings), sample, cut | load, price, read probabilities, import a law, draw; the cut pricing; the natural domain; the solver's calculus; read a countable grammar from a finite description through its ends, rule cut, fold and local rate; price a recursive program at finitely many vertices and read its return | G1, G2, G4, G5, G7, G8, G10, G11, G51, G85, G101, G105, G109, G117, G121, G126, G130, G132–G135 |
| L1 sweep | counting/ (with blocks), flat, bases, structure/automaton + automaton_product + yield_automaton, sweep/, enumeration/ | run the ramp sweep from a named base (the unit base by default for a bare grammar) or Laps (the Diversity base by default); enumerate | G63–G69, G24, G25 (at Laps too), G79, G90–G92 (numerical evidence) |
| L2 measure | measure/ (with spine, coverage, images, strings, fringe, chains, normal_bound, image_laws) | entropy, divergence, visits, collisions, discovery exponent, cross-reading, the stage certificate; the spine, coverage, forgotten images, the string law; the normal bound of a corpus total; image laws | G3, G4 (the bottleneck, II.60), G12–G16, G24 (V.19), G40 (the normal bound, VI.46), G61, G62, G70, G71, G73, G74, G81, G95, G99, G100, G103, G104 |
| L3 tune and estimate | moves/ (with tune, likelihood), estimation/, target/ | mix, shrink, temper, escort, re-charge, second-order tuning; the likelihood gradient and the Jacobian determinants; fit from a corpus; targets; a linear objective of the expected uses | G6, G38–G47, G50, G52, G53, G82, G83, G86–G89, G97 |
| L4 structure | structure/ (change, policy, one module per change, primitives, weighting, yield_cycles) | every structure change with its record and undo; the finite-machine weighting | G31–G33, G36, G37, G49, G57–G60, G72, G75–G78, G80, G84, G102 |
| L5 extension | families/diversity (with diversity_certified) | the Diversity charge, a family that reads the solution below (IV.D6) | G54 |

Within a layer, `tests/test_layers.py` gives each module its rank in the import order (the length of its longest chain
of module-level imports), which may sit below the layer's other modules: `_frozen` is at 0, `countable` at 5 and
`recursive` at 7 (one above `phases`). A split module's pieces sit below its facade, often well below it:
`draw_conditioning` 2; `solve_bracket`, `solve_calculus` 4 (`solve` 5); `draw_readings` 4 (`draw` 7); `domain_point`
6, `domain_line` 8 (`domain` 9); `families.diversity_certified` 5 (`families.diversity` 8);
`measure.counting_function`, `measure.radii`, `measure.spans` 6 (`measure.counting_sequence` 7);
`measure.maxent_radius` 6 (`measure.maxent` 8); `estimation.corners` 8, `estimation.enclosure` 9
(`estimation.decision` 10); `estimation.asymptotics` 10 (`estimation.estimators` 11); `moves.inputs` 3 (`moves.frame`
8); `moves.ceiling` 9 (`moves.mixing` 10); `structure.derivation_maps` 4, `structure.emphasis` 8 (`structure.change`
9); `structure.state_masses` 5, `structure.yield_automaton` 6 (`structure.automaton_draw` 9);
`structure.weighting_machine` 9 (`structure.weighting` 10); `sweep.laps.forced_skeleton` 9,
`sweep.laps.forced_constants`, `forced_one_law`, `forced_pairs`, `forced_powered` 10, `sweep.laps.forced_law` 11
(`sweep.laps.forced` 12).

L1 comes right after L0 because the sweep is the program's headline: a bare grammar in, ever larger and more
varied derivations out. Only the parts of measure that the sweep needs (collision probability, size law) are
pulled forward into L1.

## 7. How the package is checked

- **The guarantee tests** (`tests/guarantees/`) were written from the guarantees and the public API alone, without
  the implementation in view, so they check the specification and not the code's own idea of it; each opens by quoting the
  guarantee it checks, and a test compares the quotations with `docs/GUARANTEES.md`.
- **Fidelity:** the code is read against the book's statements and the Lean theorems' readings, and anything the
  Lean does not give is reworded to what it gives ("checked", "bounded", "read from the grid"); every cited label
  and Lean name is checked mechanically (`tests/test_book_labels.py`, `tests/test_lean_citations.py`).
- **Release:** the default suite, the slow suite and the `timing` tests (run alone on an idle machine) pass; a fresh
  clone, and the unpacked source archive, install and pass the default suite with nothing else on the machine.
