# The guide to scfg

`README.md` says what the package is and prices, draws from, measures and aims one small grammar. This file is the manual,
in the order of the tour below: load a grammar, price it, read a law of your own, draw, measure, fit, aim, change the
grammar, and then what goes beyond a finite grammar and the step charge. The last sections are for looking things up. A
label such as I.10 names a statement of the book, G1 a guarantee ([Where this comes from](#where-this-comes-from)).
`docs/SCALE.md` has the timings.

**Contents.** [A 10-minute tour](#a-10-minute-tour) ·
[Load a grammar](#load-a-grammar) ·
[Price it](#price-it) ·
[Read a law of your own](#read-a-law-of-your-own) ·
[Draw derivations](#draw-derivations) ·
[Sweep](#sweep) ·
[Laps](#laps) ·
[Enumeration Sweep](#enumeration-sweep) ·
[Measure](#measure) ·
[Tune and estimate](#tune-and-estimate) ·
[Targets](#targets) ·
[Change structure](#change-structure) ·
[Bring your own charge family](#bring-your-own-charge-family) ·
[Countable grammars](#countable-grammars) ·
[Recursive programs](#recursive-programs) ·
[Types you will hold](#types-you-will-hold) ·
[Keywords](#keywords) ·
[Errors](#errors) ·
[Where this comes from](#where-this-comes-from) ·
[The statements behind each section](#the-statements-behind-each-section)

**Every code block in this file runs** (`tests/test_readme.py`), and where a comment opens with the value of its
line the test holds that value against the run. Each section starts from these
lines, which the rest of the file calls `g` and `p`:

<!-- setup -->
```python
import scfg

g = scfg.Grammar.from_text('''
    expr   -> expr "+" term | term
    term   -> term "*" factor | factor
    factor -> "x" | "1" | "(" expr ")"
''')
p = g.price()
```

## A 10-minute tour

A production is addressed as `(rule, i)`, its row `i` in its rule: `("factor", 2)` is `factor -> "(" expr ")"`.
`print(p)` shows the whole pricing, one production per line; README prints this one.

### 1. Twenty varied expressions (the sweep)

<!-- slow -->
```python
sweep = scfg.Sweep(g, budget=0.05)        # at most 5% repeats over the whole run
for count, d in sweep.draws(seed=1):      # endless: you stop it
    print(d.text)
    if count == 20:
        break
# x*x, x+1, 1, (x*x), (1*1), (x), x*1+1, 1*1*(x), x*x*1+x*x, ... ever larger, ever more varied
```

The sweep needs no probabilities: it starts from the grammar's *unit base* (equal shares at the unit charge: each
production contributes equally to the size; other bases by name, see [Sweep](#sweep)) and, stage by stage, draws
larger sizes more often (the base's odds kept within each size), just enough to keep repeats under the budget; it
installs nothing. Its only state is the draw count: `sweep.draw(5000, seed=1)` is the 5000th draw, whatever ran
before. These 20 draws take about 1 s, nearly all of it choosing the first stages' laws (see [Timings, memory and
limits](SCALE.md)).

### 2. Fit 50 derivations and compare

```python
corpus = p.sample(50, seed=1)
fit = scfg.estimate(g, corpus)            # shares read off the counts; an Estimate
print(fit.priced)                         # the fitted pricing, printed like p
p.divergence(fit)                         # 0.0114 nats: KL(p ‖ fit), derivations drawn from p
fit.priced.expected_size()                # 6.82, against p.expected_size() = 6.22
```

`fit` is a record; its pricing is `fit.priced`, and anything that takes a pricing takes `fit` too.

### 3. Expected size 15, and a production used at most twice on average

```python
big = p.with_expected_size(15)            # the law closest to p whose derivations average 15 steps
big.priced.expected_size()                # 15.0

ans = scfg.count_conditions(p, [
    scfg.Expect.total_size() == 15,
    scfg.Expect(("term", 0)) <= 2,        # term -> term "*" factor: at most twice per derivation on average
])
print(ans)                                # each condition, its value and its multiplier
scfg.measure.production_visits(ans.priced)[("term", 0)]   # 2.0
```

"Closest" means least divergence from `p`. Conditions are linear in the expected uses of
productions and rules; impossible ones are refused with a certificate that says why.

A mean of 15 is no typical size of 15. Where a body calls several rules, the mean can come from a few very large
derivations: half the draws of `big.priced` have at most 8 nodes, and on `grammars/json_value.json` a mean of 100 leaves
the median at 2. To draw derivations of about a chosen size, see [Derivations of a chosen
size](#derivations-of-a-chosen-size).

### 4. Mask a production, look, undo

```python
change = p.mask(("factor", 1))            # forbid factor -> "1": a smaller grammar, re-priced
print(change.priced)                      # factor now has two productions, rows 0 and 1
change.record                             # what was removed, with its share
back = change.undo().priced               # the original pricing, the mask made at the old shares (the default)
```

Every structure change returns a `Change`: `.priced` is the new pricing, `.undo()` the way back, `.applied_to()` the
pricing it was made from.

### 5. A 30/70 union, and draws from it

```python
q = scfg.Grammar.from_text('''
    num   -> digit | digit num
    digit -> "0" | "1" | "2"
''').price()
u = scfg.union(p, q, mixture=[0.3, 0.7])  # a new start: expr 30% of the time, num 70%
[d.text for d in u.priced.sample(8, seed=3)]   # ['x+1', '1*x', '21', '0', '0', '1', '2', '1']
```

The mixture names the law; the program installs only the start shares that produce it (`0.8939`
and `1.1061` here: printing `u.priced` shows them).

### 6. A real grammar

`grammars/real/` holds the parser rules of four ANTLR grammars (C, Java, PL/SQL, Python 3.14)
converted to context-free grammars.

<!-- slow -->
```python
py = scfg.Grammar.load("grammars/real/python.json")   # 418 rules, 725 productions
len(py.pruned)                            # 17 rules the start never reaches, removed
pp = py.price()                           # 0.03 s
pp.expected_size()                        # 2.9: the equal-share law mostly writes an empty file
[" ".join(d.tokens) for d in scfg.enumerate(pp, count=3, order="probability")]
# ['EOF', 'pass ; NEWLINE EOF', 'pass NEWLINE EOF']: the most probable programs (0.3 s);
# on a grammar whose size law has a heavy tail, bound the search by the clock:
scfg.enumeration.ProbabilityOrder(pp, max_seconds=60).first(3)   # returns at once here; a search past 60 s is refused with its numbers

sweep = scfg.Sweep(py, budget=0.05)       # the unit base (the default) of 418 rules: 0.6 s
for count, d in sweep.draws(seed=1):      # 10 draws: about 1 s
    if count == 10:
        break
" ".join(d.tokens)                        # the 10th draw, a longer program
```

## Load a grammar

```python
h = scfg.Grammar.from_text('''
    stmt -> "if" cond "then" stmt | "skip"     # a comment
    cond -> "x" | "not" cond   [cost=0.5, label=neg]
''')
h.rules                                   # ('stmt', 'cond'); the first rule is the start
h.rule("cond")                            # its productions, each printed as its key and text
h2 = scfg.Grammar.load("grammars/expr.json")          # fuzzingbook JSON
h3 = scfg.Grammar.from_dict({"<S>": [["<S>", "<S>"], ["a"]]})
h4 = scfg.Grammar({"S": [["if", scfg.Ref("S")], ["skip"]]})   # in code: a token is a str, a reference a Ref
h.rule("cond")[1].body                    # ('not', Ref('cond'))
h.rule("cond")[1].content                 # ProductionContent(tokens=('not',), cost=0.5, label='neg', ref_count=1)
```

The text form:

| you write | it means |
|---|---|
| `name -> production \| production` | a rule; the first rule is the start (or name it by a line `%start name`, or pass `start="..."`) |
| a line starting with `\|` | more productions of the rule above |
| `"+"`, `'it\'s'` | a token (Python string escapes) |
| `expr` | a reference to the rule `expr` (letters, digits, `_`, inner `-`) |
| `` `Simple Statement` `` | a rule name that is not an identifier, between backquotes (`\` escapes `` ` `` and `\`) |
| `ε` | the empty production (a production with nothing in it is an error) |
| `[cost=0.5, label=leaf]` | attributes of the production they close; a label in quotes may hold any character, a comma or `]` included |
| `# ...` | a comment |

In JSON a symbol `"<X>"` is a reference exactly when `X` — any characters, spaces included — is a
defined rule. A brace-wrapped `"<{...}>"` is a token, as is `"< x >"`; any other `"<x>"` naming no
rule is an error (pass `undefined="token"` to read it as a token). A production may be an expansion
string (`"<term> + <expr>"`) or a pair `[production, {"cost": 0.5}]`. The start is the key spelled
`"<<Name>>"` if there is one, else `"<start>"`, else the first key. `g.to_text()`, `g.to_json()` and
`g.save(path)` write a grammar back (`.json` selects JSON): reading it gives an equal grammar, and a grammar the form cannot
carry is refused. [Save a pricing](#save-a-pricing) saves the numbers too.
`grammars/README.md` names the example grammars, small and real.

Building a grammar runs the gate, so every `Grammar` is one the program accepts:

```python
try:
    scfg.Grammar.from_text('S -> A | "b"\nA -> A "x"')
except scfg.NotProductive as err:
    print(err)        # not productive: no finite derivation from rule(s) A (...)

scfg.Grammar.from_text('S -> "a"\nX -> "x"').pruned   # ('X',): unreachable rules are removed and listed
```

## Price it

```python
p.solved_charge["expr"]                # Γ̄(expr) = 6.21991
p.solved_charge_through[("expr", 0)]   # Γ̄(p) for production 0 of expr: 10.6181
p.probability("expr", 0)                 # 0.2929: output of the pricing, never an input
p.probabilities.array                    # every map also has .array, in grammar order
p.productions[6]                         # Production(('factor', 2): "(" expr ")")
p.mean_matrix()                          # expected children of each rule under each rule
p.spectral_radius()                      # 0.61691, below one at every pricing

g.price(charge=scfg.StepCharge())        # the default, spelled out: the same pricing as p
u = g.price(charge=scfg.UnitCharge(), shares={"factor": [1.5, 1.2, 0.3]})
```

- **Charges** (`charge=`): a `scfg.ChargeFamily`, such as `scfg.StepCharge()` (the default, `1 + cost`),
  `scfg.UnitCharge()` (`1` everywhere; then `Γ̄` is the expected size), your own family
  ([below](#bring-your-own-charge-family)), or a fixed positive charge as an array or `{(rule, i): value}` that names
  every production.
- **Shares** (`shares=`): positive, summing to each rule's production count; `{rule: [m…]}`,
  `{(rule, i): m}` (a rule named this way is given whole) or an array. Rules not named keep equal
  shares. A share is never 0: to forbid a production, [mask](#change-structure) it.

Moving along the pricing coordinates always re-solves:

```python
p.with_shares({"factor": [1.5, 1.2, 0.3]})   # same skeleton and charge, other shares
p.recharge({("factor", 2): 0.7})             # the charge becomes γ·e^h: dearer, so drawn less
p.recharge({("factor", 2): 0.7}).probability("factor", 2)   # 0.0571, from 0.0648
p.share_transfer(("factor", 0), ("factor", 2), 0.3)   # 0.3 of the third's share to the first, re-solved
p.share_transfer(("factor", 0), ("factor", 2), 0.3).probability("factor", 0)   # 0.5414, from 0.4676
```

Re-charging one production cheaper draws it strictly more often and every other production of its
rule strictly less, at every rule with at least two productions, on every grammar; a rule's only production is drawn
with probability one whatever it is charged. Re-charging several at once moves every row by
self-compensation: with the growth `g = Γ̄′/Γ̄` of every rule and production, a production gains
probability exactly when its solved charge grew less than its rule's (`g(q) < g(R)`), and
cheapening every production a derivation uses by one common factor (and every other production by no
more) never lowers that derivation's probability; cuts of different sizes can lower it.
A re-charged pricing carries a fixed charge (`family` is None).

Moving share between two productions of one rule, every charge held (`p.share_transfer(receiver,
giver, δ)`, `0 < δ <` the giver's share), draws the receiver strictly more often and the giver strictly
less, on every grammar. Every solved charge moves one way: down when the receiver is the cheaper of
the two (the smaller `Γ̄(p)`), up when it is the dearer, strictly exactly at the rules that reach the
rule (and the productions that reference one), and not at all when the two are equally dear (then
only that rule's row moves, by `m′/m`). The largest proportional change is at the rule itself, and
the two productions keep the order of their solved charges.

**Pricing a production out is not masking it.** A huge `h` on the productions outside a kept set
converges to the mask's law only where the kept productions leave every rule productive. At a rule that cannot
finish without a priced-out production, the rows converge to a law that keeps the priced-out
productions with positive probability (on `R -> R | R | ""` with the second stay and `""` priced
out, the rows tend to `(1/3, 0.195, 0.471)`, not `(1, 0, 0)`). To forbid productions, mask them.

Certificates of the solve:

```python
cert = p.certificate()
cert.spectral_radius, cert.subcriticality_bound   # 0.6169 <= 0.8392: a cheap upper bound
cert.residual, cert.supersolution                 # 3e-16, True
scfg.certify.verify(p.mean_matrix(), cert.subcriticality)   # True
p.solution                                        # a scfg.SolveResult, the solver's record: Γ̄, epochs, Newton steps
```

- `residual`: how far `Γ̄` is from a fixed point, relatively. Every `Γ̄` returned has a residual of at
  most `1e-10`; otherwise `SolveFailed` is raised.
- `supersolution`: the operator maps `Γ̄` below itself, in the floats and up to a slack of `1e-12`.
  `upper_bound_factor` is what `Γ̄` certifies, checked under outward rounding: the exact fixed point is at
  most `upper_bound_factor · Γ̄` (a few roundings above one here). At a Diversity pricing a solved charge can lie
  below the smallest double, where that product says nothing: read `bracket`, whose ends carry their logarithms
  there (`cert.bracket[1].log`).
- `stopping_epochs`: the epoch (one pass updating every rule) at which the plain iteration from zero
  first moved no value by more than half the least charge; that it happens at all certifies that
  every rule is productive. It is `None` when that did not happen within `max_epochs` (10,000 unless you
  say otherwise: `p.certificate(max_epochs=100_000)`), which says nothing either way.
- `bracket`: `(Γ̄^lo, Γ̄^hi)`, a lower and an upper end around the exact solved charges, each checked
  with the rounding of every float operation counted against it; `width` is their largest relative
  gap (about `1e-13` here). `output_lo`, `output_hi` are what that gives for every probability: the exact
  output lies between them (`output_width` apart at most). They are read from the charge, the shares and
  the bracket, and are bounds, not rows of a law: neither sums to one.
- `subcriticality`: the Collatz–Wielandt vector behind "this law is subcritical" ([Certified
  answers](#certified-answers)), checked on the mean matrix of `output_hi`, so it speaks for the exact law, not only
  its floats: `cert.subcriticality.bound` is a certified upper bound on `ρ`, and `scfg.certify.verify(p.mean_matrix(),
  cert.subcriticality)` re-checks it against the mean matrix (the bound leaves the room the matrix's own rounding
  needs). When the solve finds no checked supersolution (so no bracket), it falls back to the float law and
  `cert.subcriticality_of` says `"float law"` (else `"upper"`).
- `charge_certified`: which charge those checked claims are about. `"exact"`: the stored charge is
  the charge (a data family, a fixed charge). `"band"`: a charge that reads the solution below (the
  Diversity charge) is enclosed in a certified interval, and `bracket`, `output_lo`, `output_hi` and
  `subcriticality` speak for the law at the exact charge, not its float reading — as do the row
  bounds of `scfg.bracket.row_bounds` and every enclosure built on them (`visits_bracket`,
  `expected_size_bracket`, `entropy_bracket`, ...); `charge_error` is the `ε` with
  `(1 − ε)γ ≤ γ̂ ≤ (1 + ε)γ`, and the stored rows lie within `row_error_factor = (1 + ε)/(1 − ε)` of
  the exact ones. `"stored"`: such a charge with no certified interval (your own `ComponentCharge`
  unless it fills `supply_band`): the claims, and the enclosures, are about the stored float charge.

### Save a pricing

A pricing is its grammar, its charge and its shares; everything else is solved from them. So write those three, and price
again:

```python
import json, pathlib, tempfile

r = g.price(shares={"factor": [1.5, 1.2, 0.3]})
scratch = tempfile.TemporaryDirectory()          # in place of a folder of yours
folder = pathlib.Path(scratch.name)
g.save(folder / "expr.json")
(folder / "pricing.json").write_text(json.dumps({"charge": r.charge.array.tolist(), "shares": r.shares.array.tolist()}))

saved = json.loads((folder / "pricing.json").read_text())
again = scfg.Grammar.load(folder / "expr.json").price(charge=saved["charge"], shares=saved["shares"])
again.probability("factor", 0) == r.probability("factor", 0)      # True: the same doubles in, the same pricing out
```

The arrays are in grammar order, which the file keeps. A re-loaded charge is a fixed one: to keep a family, pass the
family again in place of the numbers (at a Diversity pricing do that, since its charge belongs to the cut skeleton).
Between processes on one machine, `pickle` and `copy.deepcopy` take a `Grammar`, a pricing and every record as they
are. A pricing keeps its own copies of the arrays it is given, and its arrays are read-only.

### Certified answers

Every yes/no answer about finiteness — is this law subcritical, does this sum converge, is this order
above the escort's abscissa of convergence, is this parameter below the singular point — comes with a
small vector that proves it, checked with the rounding of every float operation counted against it
(`scfg.certify`):

- "finite": a vector `u > 0` with `M u ≤ c·u`, `c < 1` (for a sum over derivations: a point `b` the
  system maps below itself, so the sum is at most `b`);
- "infinite": a vector `v > 0` with `M v ≥ g·v`, `g > 1` (for a sum: a point below the sum where the
  system grows);
- neither: the input sits within rounding of the edge. The program then refuses with
  `scfg.Undecided` (a `Refused`) and the numbers, instead of guessing.

The boundaries (the discovery exponent, the pressure, the divergence order, the singular point) are
bisected on these verdicts only; a probe the floats cannot decide is stepped around, never read.
`scfg.measure.counting_sequence.abscissa_bracket` and `scfg.flat.singular_bracket` return the bracket with its
certified ends; `p.imported.share_error` bounds the error of imported shares. The cost: in a band of
about `1e-8` around a critical sum (a polynomial system's Jacobian with radius within about `2e-8` of
one) and about `1e-13` around a critical law, answers are `Undecided` where floats alone would guess. (`phases.phase`
goes further: a component of up to 64 rules that the floats do not place is placed in exact arithmetic on the rows as they
are stored, each over its own sum.)

### More readings of the pricing

These read the pricing or the grammar and change nothing (the book's *The pricing output*, *Canonicity and the
harmonic mean*, *Rescale and ceiling*, *Masks and closed faces*, *The mean matrix counts children*).
`scfg.priced.implied_charge(grammar, gbar_rule, gbar_prod, m)` reads the one charge that a given set of values and
shares solve, and refuses, naming the failed condition, where none does; the charge goes back in as a charge.
`scfg.operator.mean_shape_operator(sys, phi)` is the operator of another mean (the program's mean shapes and rungs are
the Bajraktarević and Lehmer means): `phi` a shape positive on `(0, ∞)`, or a number `r` for the rung `u^r`, with the
law it induces, its own share vector and its tangent; `rung_fixed_point(sys, r)` finds a nonnegative fixed point of a
rung's operator and refuses where it finds none (one exists at every `r < 0`, at equal shares and at any other
positive shares, I.17(h); at `r ≥ 0` both cases occur at equal shares: `R -> "t" | R R` has none, while `R -> "t" |
"u" | "v" | R R` at the unit charge has `x = 2` at `r = 0`). `scfg.moves.ceiling.selection_bound(grammar, shares)` is
the selection bound `ρ_sel`, which bounds the spectral radius at every positive charge, by policy iteration and
attained by a selection, and `ceiling_bound` the bound computed before any solve from the depth-lowering witness share
(`moves.witness_share`; the same share sets the margin of `shrink(·, λ, toward=base)`).
`scfg.linear.component_row_sums` reads each linear component's row sums (at most one, below one at an exit).
`measure.generation_counts(p, k)` is `M^k`, the expected number of nodes of each rule `k` generations below a node of
each rule.

**The solver's calculus** (the book's *The tangent calculus*, *Fair iteration: rate and rescaling*, *No
bounded-depth certificate*, *Layers, re-solving and masked limits*). `scfg.solve_calculus.sensitivity(p, dgamma, dm)`
is the derivative of the solved charges along a change of the charge and of the shares;
`scfg.operator.remainder` and `error_source` are the remainder and the fixed-point-weighted error source of
a trial state against `Γ̄`; `scfg.solve_calculus.rate_constant(sys, gbar)` is the rate constant
`υ_min = min_R Φ(0)(R)/Γ̄(R)`. `scfg.certificate.depth_test(sys, x, gbar, K)` is the depth-`K` test with its
profile, defect, truncated sum and slack: the frame in which the book shows that no certificate of bounded
depth certifies the one-bit bound on every grammar.

A share step can be warm-started from the solved pricing: `scfg.solve_calculus.share_step(g, γ, m, Γ̄, m′)`
returns the first-order predictor `x_pred`, the tangent margin `θ` and `radius(a) = (θ/8)·√(a/(1+a))`;
within that radius `(1 + a)·x_pred` passes the supersolution test at `m′` (`start(a)` returns it,
checked, or None).

## Read a law of your own

### Bring an outside law (RECAST, IMPORT)

The program works with subcritical grammars only, and the core never accepts one that is not. Holding a
probability table:

- want a grammar from your table → `g.recast(table)`, then `g.import_probabilities(rows)` (a safe table
  imports directly);
- want draws at your own odds → `scfg.Drawer.window_own_odds(g, table, a, b)`: draws and their densities, nothing installed
  ([More drawing operations](#more-drawing-operations-coverage-mixtures-densities-pairs)).

A size is the number of derivation nodes (production applications), not tokens: the
one-token output `'1'` of the draw below has size 3.

**RECAST** (`g.recast`, `scfg.recast`) reads any table — a law, a weight file or a weighted grammar — as a subcritical
grammar and hands you its rows with a report (a `scfg.RecastReport`): the adjusted table in your hands before anything
is installed. A table that is supercritical, or critical (the generator finishes with probability one, but its
expected size is infinite: a tight grammar of infinite expected length), is read through its *size-tilted reading* at
a *size target*: the named law of the table (the normalised law of that weighted grammar) scaled by one number `x`
below the *radius of convergence* of its size series (the largest `x` at which the scaled table still sums over the
derivations), chosen so that the expected size meets the target. What it keeps: within each size every odds between
derivations is yours. What it changes: across sizes the odds move by `x^{n−n′}` alone — the stays turned down (`x <
1`) or up (`x > 1`), nothing else changed. The default target is your own expected size when the reading at `x = 1` is
exact: the exact import of a subcritical law; for a supercritical one, its law conditioned on finishing (the
community's renormalisation of an inconsistent grammar into a tight one) when that is subcritical. Otherwise (a
critical law, a supercritical one keeping a critical cyclic component under the start, a weighted grammar of infinite
expected size) it is the unit base's expected size on the support; name any other with `target=`. The report gives
`x`, `radius`, `expected_size_before` (your own law's, `inf` when it does not finish or has no finite size),
`size_target`, `expected_size` (the size reached; `target_miss` is its relative distance from the target, visible only
close to the radius of convergence), `finishing_probability`, `change` (in words), what was masked, dead and pruned,
and `exact` (`x = 1` and nothing dropped). Without a `target=` the one error is a table under which nothing finishes
from the start. A target that no expected size can meet is refused too (`InvalidArgument`), and so is one so close to
the radius of convergence that the doubles cannot reach it (`Unrepresentable`, which names the largest expected size
they can), or a reading with a probability below the smallest double: name another target.

**IMPORT** (`g.import_probabilities`) reads a safe table — a subcritical law whose every visited rule finishes, or a
weighted grammar whose named law (its weights normalised by its totals) is one — exactly, as the share vector whose
pricing reproduces it (at the step charge or any `charge=`); it never converts. Any other table is refused with a
message that says to recast it first and names the window; a law so close below critical that no solve certifies its
expected size raises `Undecided`, which holds the spectral radius reached. `.imported` reports the expected size, what was masked and
pruned, `residual` (how far the pricing output is from the law) and `share_error` (a certified bound on the shares'
relative error).

```python
b = scfg.Grammar.from_text('S -> S S | "a"')
b.import_probabilities({"S": [0.4, 0.6]}).shares    # {('S', 0): 1.76, ('S', 1): 0.24}: a safe table, exact

try:
    b.import_probabilities({"S": [0.5, 0.5]})       # critical: refused
except scfg.Refused as err:
    print(err)                                      # ... Call scfg.recast(grammar, table) first ... window_own_odds ...

rows, report = b.recast({"S": [0.6, 0.4]})          # supercritical: x = 1, its law conditioned on finishing
report.finishing_probability, rows                  # 2/3, {('S', 0): 0.4, ('S', 1): 0.6}
rows, report = b.recast({"S": [0.5, 0.5]}, target=5 / 3)   # critical: read below its radius of convergence
report.x, report.radius, report.change              # 0.8, 1.0, 'stays turned down; odds within each size unchanged'
c = b.import_probabilities(rows)                    # the adjusted table, installed: rows (1/5, 4/5)

w, _ = b.recast({"S": [1.0, 1.0]}, reading="weights")   # a weighted grammar: weights multiply
o = scfg.Drawer.window_own_odds(b, {"S": [0.5, 0.5]}, 1, 5)   # the window: draws only, nothing installed
```

- `reading=` says how the table is read: `"law"` (rows summing to one, the default), `"frequencies"` (a
  generator's weight file: each row normalised), `"weights"` (a weighted grammar whose weights multiply
  along a derivation).
- The table is read on its *live* support: a zero entry masks its production; a rule with no derivation
  of positive weight is dead and dropped with every production that references it; rules never visited
  are pruned and need no row.

A size target moves the law, and the report says by how much, production by production (II.58): `move_to_target` reads your
table at the target's own expected charges, in a `scfg.TargetMove`.

```python
rows, report = b.recast({"S": [0.6, 0.4]})
move = report.move_to_target()          # a scfg.TargetMove, at the step charge (or charge=...); nothing installed
move.move, move.excess                  # [0.88, -0.08], [0.4]: per production; per rule, how far your shares exceed scale one
move.ledger, move.divergence            # [0.405], 0.4055: ln(3/2) = KL(target ‖ your law), rule by rule, and its total
```

### Will it finish? The phases

`scfg.phases` reads a proper law, whatever its spectral radius, and says how its derivations behave. The rows are the
caller's: one probability per production, in grammar order; nothing is installed.

```python
from scfg import phases

f = scfg.Grammar.from_text('S -> S S | "a"')
ph = phases.phase(f, [0.6, 0.4])
ph.phase, ph.spectral_radius               # 'supercritical', 1.2
ph.finishing                               # [0.6667]: a derivation from S finishes two times in three
ph.finishes_with_probability_one           # False
phases.supercritical_reading(f, [0.6, 0.4]).conditioned_law   # [0.4, 0.6]: the law of the runs that finish

phases.phase(f, [0.5, 0.5]).phase          # 'critical': it finishes, at an infinite expected size
phases.depth_tail(f, [0.5, 0.5], 100)[-1]  # [0.0188]: the chance of a node at depth 100, close to its limit form 2/100
phases.critical_reading(f, [0.5, 0.5]).depth_tail_limit       # [2.0]: n · P(a node at depth n) tends to it
```

`phase` reports each cyclic component too (`.components`). `.certified` says that the phase is proved: by outward rounding,
or, within a rounding of critical, by exact arithmetic on the rows as they are stored (components of up to 64 rules).
`certified=False` means that `.phase` is a float reading, and then `finishes_with_probability_one` and
`expected_size_finite` are `None` unless something else settles them. A law is read as stored, each row over its
own sum: `[1/3, 2/3]` on `S -> S S S | "a"` is critical, exactly. `criticality` is that list alone. `generation_means`,
`generation_function`, `generation_law` and `deep_generation_law` read the nodes at one depth; `deep_root_law` and
`yaglom_transform` read what a derivation looks like given that it is still running at depth `n`.

### The dial

Shares that need not sum to a rule's production count have a *share scale*, the sum over the count; a share vector has
scale one at every rule. Every proper strictly positive law is the output of shares at one common scale, at every
scale above its spectral radius (I.43): `scfg.dial` turns that scale. A law's own radius is where the dial stops, and
a subcritical law is one that is reached at scale one.

```python
from scfg import dial

f = scfg.Grammar.from_text('S -> S S | "a"')
law = [0.6, 0.4]                                 # supercritical, radius 1.2: no share vector prices it
dial.radius(f, law)                              # 1.2: every scale above it is open
m = dial.read_off_at_scale(f, law, 2.0)          # [1.68, 0.32]: its shares at scale 2, divided by the scale
dial.chart_at_scale(f, m, 2.0)                   # [0.6, 0.4]: and back, the output at the shares 2·m
dial.discounted_expected_charge(f, law, 2.0)     # [1.25]: the expected charge, a node k steps down counted 2^-(k+1) times
dial.far_end_shares(f, law), dial.near_end_shares(f, law)   # [1.2, 0.8] and [2, 0]: the shares' limits at scale → ∞ and → 1.2
thin = dial.thinned_skeleton(f)                  # every reference kept or dropped: S -> ε | S | S | S S | "a"
dial.thinned_law(thin, law, 2.0)                 # [0.15, 0.15, 0.15, 0.15, 0.4]: each kept with probability 1/2; subcritical
```

Also here: `share_scale`, `charge_per_node`, `discounted_expected_charge_through`; `law_family_shares` (the unnormalised
shares that price a law at a chosen solution) and `growth_rate_bounds` (bounds on the radius read from any shares);
`perron_vectors`, `size_biased_law`, `size_biased_shares` and `wall_shares`, what the shares look like where the dial stops;
`pole_order` and `leading_coefficient`, how fast the discounted charge grows there. All of them read and install nothing.

## Draw derivations

```python
import numpy as np

d = p.sample(seed=5)                      # one derivation
d.text, d.tokens, d.size                  # '1', ('1',), 3 production applications
print(d.tree())                           # d.tree(40): the first 40 nodes of a large one
batch = p.sample(100, seed=1)             # a tuple of 100
p.sample(5, seed=np.random.default_rng(3), rule="term")   # a Generator works too; any rule
d.accumulated_charge(p.charge)            # the accumulated charge of its nodes; its mean is Γ̄(start)
                                          # (at a cut pricing, Γ̄ is the mean over the piece:
                                          #  scfg.cut.piece_charge; the whole tree: scfg.cut.rechart)
```

Randomness comes only from `seed`: an int gives the same draws every time, a numpy `Generator` is
used as is, and no seed draws fresh entropy. Derivations can be arbitrarily deep: nothing recurses.
`d.text` joins the tokens with no separator; `" ".join(d.tokens)` spaces them.

### Conditioned draws: a reach label, a window, quotas

```python
d = scfg.Drawer(p)                        # the drawing layer's facade over one pricing
w = scfg.Grammar.from_text('S -> S S | R | "a"\nR -> "b"').price()
scfg.Drawer(w).reach("R", 2).draws(5, seed=1)   # R reached in about 97 % of draws (37 % under w itself)
win = d.window("count", 2, 3, production=("factor", 2))   # "( expr )" used 2 or 3 times
win.draws(3, seed=1)                      # drawn top-down; method="rejection" draws the same law
win.law.divergence()                      # 3.90 nats = −ln P(window): rejection would take e^3.90 ≈ 49 draws
d.window("height", 6, 8).draws(3, seed=1) # the height in [6, 8]
d.window("size", 9, 12).draws(3, seed=1)  # 9 to 12 nodes (production applications, not tokens)
d.stratified(10, [0, 0, 0.5, 0, 0, 0.3, 0, 0.2], seed=1)  # 10 draws, size class 3: 50 %, 6: 30 %, ≥ 8: 20 %
```

Three drawers of the drawing layer, none of which installs anything. The *reach
label* steers toward a target rule with a budget `K`: a pending node draws the caller's row restricted
to the productions with a child that can reach the target, passing the budget (less one) to one such
child, uniform among them; below, the caller's rows. `K = 0` is the plain draw; it is not a conditional
of the caller's law. A *window* is the caller's law given a count of one production (capped at
`hi + 1` by default), the height or the size in `[lo, hi]`, its cost `−ln P(window)`. The *quota law* keeps the
base's odds within each size class and puts the mass `q_k` on class `k` (the last class is every size
from `len(q)` up): its size law is `q` exactly, and `d.quota(q).law.divergence()` is its divergence
`Σ q_k ln(q_k / p_k)` from the base.

A drawer has one condition. Asking a conditioned drawer for another is refused; two events are drawn together by
`Drawer(p, ProductAutomaton(first, second))` (rejection), or exactly by constraining twice,
`p.constrain(first, shares=Law()).priced.constrain(second, shares=Law())` (names of `scfg.structure`).
The tables of a condition are refused, with the numbers, past `Drawer(p, max_memory=...)` bytes (4 GiB; None: no limit).

### Derivations of a chosen size

Ask the drawer for the size (a window, a quota), or make a grammar that has no larger derivation. An expected size sets the
mean alone, and says little about one draw.

```python
import numpy as np
from scfg.structure import Law, SizeWindow

own = scfg.Drawer.window_own_odds(g, p.probabilities, 40, 60)   # p's law given a size of 40 to 60 nodes
[t.size for t in own.draws(8, seed=1)]    # [44, 49, 40, 46, 53, 40, 45, 41]
large = scfg.Drawer(p).quota([0.0] * 40 + [1.0])   # every draw larger than 40 nodes, at p's odds within each size
large.draws(3, seed=1)

capped = p.constrain(SizeWindow(1, 30), shares=Law())   # a grammar with no derivation of more than 30 nodes, at p's odds
sweep = scfg.Sweep(capped.priced, budget=0.05)          # so its sweep has none either
sizes = [capped.back(t).size for (count, t), _ in zip(sweep.draws(seed=1), range(20))]
max(sizes)                                # 23
size = [t.size for t in p.with_expected_size(15).priced.sample(1000, seed=1)]
np.median(size), max(size)                # 8, 132: the mean of 15 is carried by a few large draws

length = scfg.Expect({q.key: len(q.content.tokens) for q in g.productions if q.content.tokens})   # the number of tokens
scfg.count_conditions(p, [length == 9]).priced.expected_size()   # 13.02 nodes on average, at 9 tokens on average
```

- **A sweep with a largest size** is a sweep of the constrained grammar, as above; `capped.back(t)` is the derivation of
  your grammar. The constrained grammar has a copy of a production for each way to divide the size among its
  references (641 productions here at 30 nodes, 3,041 at 60), so on a grammar of hundreds of rules it is refused past a small
  size. There, pass over the draws that are too large (`if t.size <= 40`); the budget then counts those passed over too.
- **Start a sweep from the bare grammar**, not from a pricing with a large mean: the sweep lets the sizes grow as the
  draws need them, and from a large mean it also hands out the rare, very large derivations that carry that mean.
- **Sizes are nodes**, that is production applications, never tokens. The number of tokens is a sum over the productions, `length`
  above, and a window on it is a condition on the words
  ([`TokenAutomaton.token_window`](#conditions-on-the-words-the-yield-automaton)).

### More drawing operations: coverage, mixtures, densities, pairs

```python
w = scfg.Grammar.from_text('S -> S S | R | "a"\nR -> "b"').price()
d = scfg.Drawer(w)
c = d.coverage("R")                       # w given that R occurs (a set of rules: every one occurs)
c.law.divergence()                        # 1.00 nat = −ln P(R occurs): rejection would take e ≈ 2.7 draws
c.density(c.draws(1, seed=1)[0])          # 2.72 = Q(τ)/P(τ) = 1/P(R occurs) on every derivation using R
c.importance(lambda t: t.size <= 5, c.draws(20000, seed=2))   # ≈ 0.345: P(R occurs and size ≤ 5) under w
m = d.mixture(scfg.structure.NodeCounter(4), {1: 1.0, 2: 1.0, 3: 1.0, 4: 4.0})   # size ≥ 4 weighted 4×
m.law.start_law()                         # the size classes' masses under the mixture
c.complement().draws(2, seed=1)           # w given that R does NOT occur (rejection keeping the rejected)
d.reach("R", 2).draws(1, seed=1, labelled=True)   # the derivation with its labels (pending 2, pending 1)
d.paired(w).draws(2, seed=1)              # common random numbers: two pricings, one random stream per pair
d.antithetic().draws(2, seed=1)           # the second of each pair reads 1 − u

crit = scfg.Grammar.from_text('S -> S S | "a"')
own = scfg.Drawer.window_own_odds(crit, {"S": [0.5, 0.5]}, 1, 5)   # a critical table at its own odds, sizes 1..5
own.law.start_law()                       # sizes 1, 3, 5: 8/11, 2/11, 1/11; nothing installed
```

*Coverage* is the caller's law given that a rule (or every rule of a set) occurs: the exact conditional,
unlike the reach label, at the cost `−ln P(occurs)`; drawn top-down or by rejection. A *regular mixture*
takes any fold automaton (the node counter, a production counter, a height window, coverage) and a factor
on its accepting states: the root's state is drawn with probability proportional to its factor times the
caller's mass of that state, and below it the caller's law given the state; the ramp's stage law, the
quota law and the plain conditional are the mixtures at particular factors. Every drawer reads its
*density* `Q(τ)/P(τ)` against the caller's law, so `importance(f, draws)` estimates `𝔼_P f` from draws
of `Q` without bias wherever `Q` covers `f`'s support: draw where the cyclic components run long, estimate under the
caller's law. The *window at the caller's own odds* is what a draw given your weights asks for:
`Drawer.window_own_odds(grammar, table, a, b, cap=None)` draws your own table restricted to the sizes `a..b`
(derivation nodes, not tokens), whatever the table — subcritical or not — and at `a = b` your law given the
size. It hands back derivations of your grammar and installs nothing: the drawer offers no pricing and derives no
other drawer (name a further condition as `event=`), and its `density`, `importance` and `law` are read against your
table (a table read as `"weights"` is no law and has no density; given an `event=` there is no `law`, and asking for it
raises a `Refused`). An event multiplies the tables by the pairs of its states: they are estimated first and refused past
`max_memory=` (4 GiB). Inside, it
recasts the table, imports the rows and draws the regular mixture by the node counter at the factor
`x^{−k}` on the window's classes, which undoes the size tilt class by class. The tables and the time of a draw
grow with `b`, faster than in proportion: keep the window as short as the question allows. The complement, labelled
draws and the coupled pairs are readings: each draw reads one pricing output and each marginal is a drawer's own law.

### Finite-machine weightings

A `scfg.Weighting` is a finite machine that weighs every run over a derivation's nodes
(the book's *Finite-machine weightings: every draw is one machine*);
`Weighting.run_weight(τ)` sums the runs, and `Weighting.product(p)` reads the weighted copy: the copy totals
(certified), the total `Z` (refused at zero), the trim part, the named rows and the size check; past `max_memory=`
(4 GiB) by its estimate it is refused before it is built. The drawer
draws the forgotten image `P·W/Z` (kind `"machine"`, `Drawer(p, weighting)` or `Drawer(p).machine(w)`) for
the ten offered instances, each the machine of a draw the package already has: `Weighting.of_automaton`,
`of_coverage`, `of_counter`, `of_quota`, `of_mixture`, `of_window`, `of_reach`, `of_annotation`, `of_forced`
and `size_tilt`. A machine of the caller's own is read (run weights, product, totals, image masses) but not
drawn. `draw.own_odds_window(..., event=automaton)` takes any automaton as the window's event.

```python
halve = scfg.Weighting([0], [1.0], lambda state, production, children: 0.5 if production.key == ("factor", 2) else 1.0)
halve.product(p).total                                  # 0.933: the mean of 2^-(number of parentheses) under p
scfg.Drawer(p, scfg.Weighting.of_counter(8)).kind       # 'machine': an offered instance, which the drawer draws
```

### In order: enumeration

```python
scfg.enumerate(g, first=0, count=5)                          # by size, then canonically; fewer where the grammar has no more
scfg.enumerate(p, first=0, count=5, order="probability")     # most probable first (stopping test below)

c = scfg.Canonical(g)
c.count(7)                 # 8: derivations of size 7, an exact integer
t = c.unrank(7, 3)         # the derivation at position 3 among those of size 7
c.rank(t), c.index(t)      # 3, and 15: its position in the whole order
c.at(1000)                 # the derivation at position 1000
c.uniform(7, size=3, seed=1)   # 3 draws, uniform among the derivations of size 7
```

Both take `max_size=`, the most nodes a derivation may have: a position past it is refused, where the canonical order would
go on counting sizes.

The probability order's first `k` pass a stopping test: the search over sizes stops when the `k`
probabilities found, read from below, exceed the mass of all larger derivations, checked against the
floats' tail with a `1e-13` margin. That margin is not an a-priori bound on the floats' error, so the
order found in floats is not certified (G69's certificate is about the exact probabilities); an a-priori tail bound
is not implemented.
Ties are read at nine decimals of `−ln P` and broken by the canonical position, so the order is the
book's probability order (II.49) up to that resolution: a genuine gap below `1e-9` in `−ln P` is read as a
tie. The search is refused, with its numbers, past
`max_memory` (4 GiB; `scfg.enumeration.ProbabilityOrder(p, max_memory=..., max_seconds=...)`). A refused search
keeps nothing: raise the limit and call again.

## Sweep

The sweep fades a *base* law toward ever larger, ever more varied derivations, keeping the expected
fraction of repeats over the whole run at most the **budget** `δ`.

One call sweeps from any base: name the base, or pass a pricing.

<!-- slow -->
```python
from scfg.bases import DiversityBase, FlatBase, UnitBase

sweep = scfg.Sweep(g, budget=0.05)                         # a Grammar: the unit base, the default
sweep = scfg.Sweep(g, budget=0.05, base=FlatBase())        # another base, by name
sweep = scfg.Sweep(g, budget=0.05, base=DiversityBase())   # the Diversity base, by name
sweep = scfg.Sweep(g.import_probabilities({"expr": [0.3, 0.7], "term": [0.3, 0.7],
                                           "factor": [0.45, 0.45, 0.1]}), budget=0.05)  # your law
sweep = scfg.Sweep(p, budget=0.05)                         # any pricing as the base

d = sweep.draw(20, seed=7)             # stateless: with an int seed, a function of (seed, count) alone
st = sweep.stage(20)                   # what happens at a count
st                                     # <Stage 2: counts 10..25, strength 7.807, frontier 27, rep 0.05 (collision), KL 0.958>
st.size_law                            # {size: probability} at this stage; the last key, st.frontier, is every size from there up
st.expected_size, st.strength, st.frontier, st.relative_entropy
st.repeat                              # the repeat measure as a bracket read in floats (.lower ≤ ℛ ≤ .value), and .occupancy_lower ≤ rep
st.size_floor()                        # the proved floor on st.expected_size (SizeFloor: .size, .floor, .clause)
scfg.Sweep(g, budget=0.05, measure="collision")   # the repeat measure, fixed with the run ("exact" | "collision")
st.strength_bracket, st.kl_excess_bound   # [λ_lo, λ_hi] of the strength search; a bound on the relative-entropy excess
st.truncation, st.law_error_bound      # the truncation certificate (κ^run_j, ς^c_𝒥, gap_𝒥 against ε_tr); 2ε, the bound on KL(Q̃ ‖ Q_λ)
```

- **The base.** For a bare grammar this package takes the *unit base* unless you name another (`base=`). That
  default is the package's own: in the book the choice is the caller's and no base is singled out,
  and each guarantee in `docs/GUARANTEES.md` says which base it speaks
  about. In short (measured on the four real grammars at `δ = 0.01`; the full guide is `scfg.bases`):

  | base | what it is | on real grammars | when to choose it |
  |---|---|---|---|
  | `UnitBase()` (default) | equal shares at the unit charge: each production adds equally to the size | representative programs; rule coverage at 10⁴ draws 58–95 %, 0.4–2 ms a draw | almost always |
  | `FlatBase()` | every derivation of a size equally likely, at the unit base's expected size (the classical Boltzmann sampler) | refused on C and Java ([why](#the-flat-base-refused-where-the-floats-cannot-reach-it-the-stall-guard); the figures given here for those two are at the largest certified parameter); 96–99.99 % of its mass on the shortest program, the mean carried by giants of 10⁴–10⁵ nodes; rule coverage 3–38 %, C and Python short of 10³ draws in 30 min (the time goes into rare giants, which the mean of 20 draws in [SCALE.md](SCALE.md) misses); `StallWarning` on Python (and on C at the named parameter) | uniform-within-size studies; the exact repeat route |
  | `DiversityBase()` | equal shares at the Diversity charge (Chapter 6's reference instance): uniform on the derivations below every acyclic-below rule | large, highly varied programs (expected size C 422, Java 49, Python 2,209, PL/SQL 59,499 nodes); stages to count 100 in at most about 1 s (20 s on PL/SQL), 1 ms–5 s a draw; rule coverage at 10⁴ draws C 74 %, Java 21 %, Python 47 % | big varied inputs (stress) |
  | your law | `g.import_probabilities(rows)` passed as the base (IMPORT) | — | you have probabilities |

  A base is installed as shares (`g.unit_base()`, `g.flat_base()`; `scfg.flat` has the counting
  series), and a `Base` recipe is recomputed on a new skeleton after a structure change. Every
  base is swept the same way, with nothing to choose about charges: the stage law depends only on
  the base's law. It is drawn, not installed: the base's rows given each subtree's size class, below
  a start law over the classes. That exactly one share vector prices it on the counter's classes,
  at the base's own charge copied there (for the Diversity base, its frozen charge), is a theorem;
  an ordinary draw forms no such vector, and a recorded one (`Stage.draw(rng, record=True)`) forms it on the
  copies it takes, for inspection.
- **A stage.** Draws are grouped into stages ending at counts `3, 9, 25, 68, …` (`N_{j+1} = ⌈e N_j⌉` from `N_0 = 1`),
  numbered from 0: stage 0 holds counts 1 to 3, stage 2 counts 10 to 25.
  Each stage's law keeps the base's law within every size and changes only how often each size is
  drawn, each size's factor being `exp(−strength × staleness)`, staleness the chance that a fresh
  draw of that size repeats one already drawn. The strength is the least that meets the budget.
- **The frontier** `𝒥` is the size from which the factor is constant; the stage law is drawn
  top-down from per-rule tables up to `𝒥`, so nothing of size `𝒥^r` is ever built. The search for
  `𝒥` stops at `max_frontier` (4096) with a `Refused` carrying its numbers.
- **Repeats.** The budget is held against a *repeat measure*, fixed with the run (`measure=`): the exact expected
  repeat fraction (`"exact"`, read at a base uniform within every size, `flat.is_flat`: the flat law at any parameter,
  any law whose rows telescope along every derivation, and every law of a grammar with at most one derivation of each
  size) or the expected number of collisions (`"collision"`, read at every base, an upper bound on the exact one, so
  the budget is met with a margin). The default is exact at a uniform base and collision elsewhere; `measure="exact"`
  at a base not uniform within its sizes is read block by block where each size splits into few blocks of equal mass
  (`scfg.counting.BlockTables`, `sweep.staleness.BlockStaleness`; at most `max_blocks` per size; the two-component
  witness below has two) and refused where it does not. The choice changes the proved cost: on the book's
  two-component witness (V.22) (`S → A | B`, a rigid component `A → A | ε` beside a branching one) at the tie of its
  components, the exact measure gives linear cost below a budget threshold and logarithmic cost from it on, the
  collision measure linear cost at every budget. Either reading is a bracket read in floats, its ends moved outward by
  a relative margin of 1e-13 for the rounding (the exact one given the base's uniformity within sizes, which
  `flat.is_flat` decides) (`st.repeat.lower ≤ ℛ ≤ st.repeat.value`; the budget is met by the upper end), and
  `st.repeat.occupancy_lower` is a lower bound on the exact fraction at every base. The strength comes with its
  bracket `st.strength_bracket` and a bound `st.kl_excess_bound` on the relative-entropy excess of the stage law over
  every member meeting the budget, and the solved law's distance from the exact ramp is bounded by
  `st.law_error_bound`. The truncation certificate reads the measure's cap on staleness (`1` exact, `N − 1` collision)
  and the truncation gap. A grammar with finitely many derivations is tabulated to its largest size, so one whose
  largest derivation has more than `max_frontier` nodes is refused when the sweep is built; there the budget
  eventually cannot be met, and the stage law is the least-repeat law nearest the base (`st.fallback`, strength
  infinite).
- **Cost.** A stage's tables cost about `(rules + references) · 𝒥` memory; a draw about 20 µs a
  node. Choosing each stage's law takes most of the time; [SCALE.md](SCALE.md#the-sweep-from-every-base) has every base on
  every real grammar. On a grammar with one derivation of each
  size (`S → a S | b`) the frontier grows linearly in the count: at a budget of 0.05 the stage at count 185 reads sizes
  up to 2413 and the stages to it take about 35 s; `Laps` is there in 2 s.
- **The cost regime.** `scfg.order_one_gap(base)` reads the gap criterion: the order-one gap is positive — and the
  sweep's frontier and expected size are `O(ln N)` in the count `N`, the expected size `Θ(ln N)` — at every base at
  which no reachable rigid component (one cycle, every stay forced) turns at the top rate; with no reachable rigid
  component it is positive at every base, nothing computed. A rigid component within the certified bracket of the
  pressure is reported (`.top`) and the verdict left open (`.positive is None`): a zero gap does not decide the cost,
  as two grammars of zero gap show: on the grammar of W-V.24′, at equal stays, the stage laws' expected size at the
  checkpoints is of order `√N`; on the grammar of W-V.24″, at the unit base, it is `O(ln N)`. `st.size_floor()` is the
  floor `(1 − (δ + c)/(1 − 1/e)) · m_P(L)` on a stage law's expected size at a size `L` holding at most `c·N` smaller
  derivations: proved of the exact sweep's stage law beyond its frontier at every base and measure, below it where the
  stage's size factor rises (checked on the stage), and carried to this stage law by the book's argument.
- **This sweep and the proved one.** The proofs are about an exact sweep: each stage's strength the
  least that meets the budget, its frontier qualified there, its law solved exactly. This sweep solves
  at the upper end of the strength bracket, qualifies the frontier there, and solves to a residual
  (`st.law_error_bound`). The results that hold of any law drawn hold of it as run; the size floor and
  the stall guard carry over by the book's argument; the statements about the exact sweep's own stage
  laws along the run (the cost regime above among them) are about the proved sweep. `scfg.sweep.sweep`'s
  Scope lists which is which.
- **Readings of the size tables** (the book's *Certificates, cost and the run*). `SizeTables.heavy_mass(n, theta)` is
  the mass the within-size law puts on the derivations of size `n` it gives at least `θ`, by branch and bound;
  `Sweep.classes(frontier)` reads the classes of a stage's family.

```python
gap = scfg.order_one_gap(p)            # which cost regime a sweep from p has
gap.positive, gap.logarithmic          # True, True: the expected size at count N grows like ln N, no faster and no slower
gap.rigid                              # (): no rigid component is reachable, so nothing had to be computed
```

**A base of your own** as a recipe is a `scfg.Base`: the charge it is stated at, and its law on any grammar. It is installed
like the named ones, as the shares the chart reads off that law, so it must be a safe law.

```python
import numpy as np

class LeafHeavy(scfg.Base):
    """Within each rule, a production without references is twice as likely as one with them."""
    def default_charge(self):
        return scfg.UnitCharge()
    def law(self, grammar):
        w = np.array([1.0 if q.refs else 2.0 for q in grammar.productions])
        return w / np.bincount(grammar.prod_rule, w)[grammar.prod_rule]      # one probability per production

LeafHeavy().build(g).expected_size()                       # 50.0
scfg.Sweep(g, budget=0.05, base=LeafHeavy()).stage(20)     # counts 10..25 of a sweep from it
```

### The flat base: refused where the floats cannot reach it; the stall guard

The flat base's parameter `x_U` is where the flat law's expected size equals the unit base's; the
book proves it always lies strictly below the singular point (I.30(b)). On the C and Java grammars of
`grammars/real/` it lies a relative `≈ 2·10⁻²⁰` below it, beyond what double precision resolves or
certifies, and `g.flat_base()` raises `scfg.Unrepresentable` (a `Refused`) naming the largest
certified parameter, the expected size the flat law has there (C 2.0004, Java 4.08) against the
unit base's (2.82, 8.25), and the first parameter refused. No other law is installed in its place;
the flat law at that parameter is still yours by name, `FlatBase(err.parameter)`. The refusal is a
double-precision limit of the package, not a clause of the book: the flat base exists (I.29(d))
at every productive grammar.

Whether a base will stall a sweep is read before the run by the *stall guard*, the proved floor on
the stage laws' expected size. For a draw count `N`, a budget `δ` and a share
`c = (1 − 1/e − δ)/2` (so `δ + c < 1 − 1/e`), `L_c` is the largest size with at most `c·N`
derivations below it and `m_P(L_c)` the base's expected size given a size at least `L_c`; every
stage law of the sweep at a count `≥ N` has expected size at least
`floor = (1 − (δ + c)/(1 − 1/e)) · m_P(L_c)` — proved at every base and repeat measure for a stage
whose frontier is at most `L_c`, and below the frontier where the stage's size factor rises. A light
tail gives `floor/L_c` below one or near it; a mean carried by rare giants gives `floor/L_c ≫ 1`.
`FlatBase.build` issues a `scfg.StallWarning` when `floor/L_c > 100` at `N = 10⁴`, `δ = 0.01`,
naming the floor. The flat base there: C 8.0·10⁴ (floor 1.8·10⁶ nodes, at the named parameter) and
Python 1.9·10³ (floor 4.1·10⁴) warn — the two whose sweeps stalled in our measurements; Java 0.54 (named
parameter), PL/SQL 9.6 and the small grammars at most 0.9 do not. The threshold is fitted on those
four real outcomes, not derived, and a small floor does not rule out a stall (the converse
fails, V.24(l)). A counting sequence to about `L_c` sizes and one linear solve: well under a second.

```python
from scfg.bases import FlatBase, stall_guard

guard = stall_guard(g.flat_base())     # a scfg.StallGuard: the floor at N = 10⁴, δ = 0.01; nothing installed
guard.size, guard.mean_beyond, guard.floor, guard.ratio   # L_c = 14, m_P(L_c) ≈ 19.9, floor ≈ 9.81 nodes, 0.70
stall_guard(p, draws=1000, budget=0.05, c=0.2)   # another base, draw count, budget and share

try:
    base = g.flat_base()
except scfg.Unrepresentable as err:    # C, Java: x_U is beyond double precision
    base = FlatBase(err.parameter).build(g)   # the flat law at the largest certified parameter, by name
```

## Laps

**Laps** spreads the draws of a law under the repeat budget without reading sizes: it changes no share, and each entry
into a cyclic component draws a minimum number of forced stays. Use it instead of `Sweep` to keep the law's own odds
above the minimum with no size counter, or to cap the cost: the knobs are `budget` (the repeat budget `δ`) and
`node_cap` (the expected nodes per draw you will pay: no stage draws more, and a cap below the expected size of the
law you start from is refused; `budget=None` with a `node_cap` is the cost mode). A bare grammar is priced at the
Diversity base (the ramp sweep's default is the unit base); name another with `base=UnitBase()`, or pass a pricing,
which is its own base.

The sweep above, the *ramp*, enlarges derivations through a size counter. **Laps** works on the
grammar and the law exactly as given, with no size read: it makes the *cyclic components* run longer. A cyclic
component is a set of rules that can reach each other. A rule of a cyclic component with at least one production
that leaves the component is an **exit rule**; a rule all of whose productions stay in the component is
**exit-free**. Each time a derivation enters a cyclic component it draws a **minimum** number of **forced stays**
from the component's **range** `L, L+1, …, L+W−1` (minimum `L`, width `W`). While the minimum is unspent, an exit
rule takes a *forced stay*: it chooses only among the productions that stay in the component, in the caller's
ratios, and the count falls by one; an exit-free rule has nothing to force — it keeps the caller's row and passes
the count on. Once the count is spent the caller's whole row decides, and the derivation leaves the component when
the caller's grammar says it does. (A *lap* is one forced stay and the caller's walk from it to the component's
next exit rule: the component is made to run a drawn number of laps.) When a stay has several children in the
component, one carries the count on and each other draws a smaller minimum of its own, so the forced part of the
tree is bushy and every path ends. No share is changed and nothing is boxed in: above the minimum every count
happens with the mass the caller's law gives it. A derivation that enters no cyclic component takes no forced
stay; when those are too heavy, the stage turns on a **switch** that walks the derivation from the start into some
cyclic component, choosing among the component-reaching productions in the caller's ratios.

A stage's law is a `ForcedLaw` (one range per cyclic component and the switch). Many internal choices (which
count went where) lead to one derivation; a derivation's mass is their sum, and every reading — `log_mass`, the
collision masses, the expected nodes per draw, the bound of the heavy-head walk — is a reading of that sum,
computed without ever writing the decorated grammar out (on the exit-free rules, one small linear system per
count, solved with checked bounds). At `L = 0`, `W = 1` and the switch off the forced law is the caller's law: it
draws the same derivations from the same seed.

**The search.** Every stage searches, stage 0 included: it starts from the previous stage's setting (stage 0 from
the caller's law) and repeats a **stop test** — walk the heavy derivations of the current setting (those of mass at
least `1/N`), add them to the stage's **cumulative head**, and read the **head-exact** repeat measure (the heavy
derivations' repeats counted exactly, the light tail by coinciding pairs); if its certified upper end is within the
budget, fix the setting (`met`). The certified upper end is outward-rounded: the head's masses are bracketed (their
log masses padded per node for rounding), the head terms read at those ends and every sum rounded outward, so `met`
carries a true upper end. A law is read at the stage's running head — the previous stages' head united with every
walk the stage's stop test has made so far, its own walk last — which contains the previous head united with the
current setting's derivations of mass at least `1/N`; a reading is valid at any fixed finite head and only falls as
the head grows, so a reading depends on the order of the stage's visits, never on a draw. Otherwise it reads every
candidate step — each cyclic component reachable from the start deeper by `d = 1, 2, 4, …` forced stays (up to its
width, so a minimum can clear an earlier stage's window in one step and a component whose exit rules alternate is
not stuck on a parity) or one step wider (`W + 1` below 8, doubled from 8), and the switch while it is off — by the
**collision** reading (pairs alone, cheap and smooth): its fall, and its change in the expected nodes per draw. The
collision reading steers, the head-exact reading certifies. A step is eligible when its fall **keeps pace** with the
budget — at least the gap divided by the steps left under `step_cap` (default 64), the gap being the part of the
collision reading a step can move (the earlier stages' own pairs are left out) — and its nodes are within
`node_cap`; among the eligible, a step that falls without adding nodes if there is one, else the greatest fall per
added node (ties: components bottom-up, `L` before `W`, smaller steps first, the switch last). When no step is
eligible or the cap is reached the stage **holds**: it installs the best setting its stop test read (the least
head-exact reading as read, the start included; re-read at the final head for the report), `met = False`,
`held = True`, no certificate. The first setting found under the budget is installed: feasible, not cheapest.

**The cost mode.** `Laps(g, budget=None, node_cap=50)` is the practitioner mode: give the nodes per draw you
will pay, get the lowest certified repeat fraction the search reaches under it. With no budget there is no gap to pace:
each stage takes, while one exists, the step of greatest fall per node among those that lower the collision reading
and stay within the cap (up to `step_cap`), fixes the setting of least head-exact reading it read, and reports
that setting's reading re-read at the stage's final head (at most the reading that chose it) in `st.reading` as the
stage's certified repeat fraction (a certified upper end at any finite head); `st.met` is `None`. A
`budget=None` without a
`node_cap` is refused (`InvalidArgument`): one of the two must be given.

**The head.** The cumulative head holds every derivation any stop test of the run found heavy and keeps scoring it
at every later stage, even at mass zero. One walk lists at most `head_cap` derivations (default 4096) and does at
most `walk_cap` units of work (default `2**24`); a walk stopped by a cap leaves the head incomplete — a smaller
head, a valid reading. At a not-yet-expanded entry into a cyclic component without choice the walk bounds the
heaviest derivation through it in closed form (about the number of its exit rules over its width), so wide such
components cost a walk nothing. Every cap counts work, never time: a stage is a function of its inputs.

**Cost.** A draw costs its nodes and one integer per open node inside a cyclic component. A component with
choices on its stays spreads mass fast as `L` rises (the heaviest mass falls at least geometrically in the
minimum, per round of the exit rules when one segment has no choice); a component whose stays have no choice
(`S → a S | b`) is spread only by its width, at the birthday rate: two entries collide with chance at most
`g_C/W_C` (`g_C` the exit rules on its cycle). Nothing about sizes is claimed for Laps. A grammar with no cyclic
component reachable
from the start has finitely many derivations: every stage draws the caller's law, `met` says whether the reading
meets the budget, and `st.note` gives the derivation count and points to the
[Enumeration Sweep](#enumeration-sweep), which lists them without repeats. Nothing is refused.

**Discovery.** Laps keeps the run-level discovery clauses of the ramp sweep at every checkpoint whose stages met the
budget (a held stage carries no certificate and voids them). Write `P` for the base's law and `μ` for a stage's forced
law. The exponent of `μ` read at a horizon `x`, `ζ = ln ν / ln x` with `ν` the number of derivations of
`μ`-probability at least `1/x`, has a ceiling at every setting, `ζ ≤ β + ln Ỹ_β / ln x` with `Ỹ_β` the decorated law's
powered sum (`law.powered_sum(beta)`, `law.horizon_ceiling(beta, x)`); and the discovery exponent, the upper limit of
`ζ` as `x` grows, is KEPT — equal to the base's — under a bounded forced-stay count (every derivation enters each
forced component at most `K` times and no exit-free cycle of a forced component passes a production with a second
in-component child; then `μ ≤ e^{D̄} P`, `law.density_bound()` reads `D̄`). Bounded entries alone never lower it but
can raise it (the book's witness W-V.43′, `X → X Y | Y`, `Y → X | e`); in which settings an exit-free cycle through a
production with a second in-component child raises it, in a forced component whose largest count is at least two, and
by how much, is OPEN.

<!-- slow -->
```python
from scfg.sweep import Laps

g = scfg.Grammar.from_text('S -> S S | "a"')
sweep = Laps(g, budget=0.01)         # a bare grammar: the Diversity base
d = sweep.draw(1000, seed=1)                # stateless: a function of (seed, count) alone
st = sweep.stage(1000)                      # what happens at a count
print(st)                                   # <LapsStage 6: counts 504..1368, ranges {S: 5+5}, rep ≤ 0.0028, …> (minimum 5, width 5)
print(st.ranges, st.switch)                 # (L, W) per cyclic component by its rules' names; the switch
print(st.reading.lower, st.reading.upper, st.met, st.held)   # the certified head-exact reading against the budget
print(st.collision_reading.upper)           # the collision reading at the same law (it steers the search)
print(st.expected_nodes, st.steps, st.path, st.walks)  # nodes per draw; the search's steps; its head walks
print(st.law.log_mass(d))                    # a derivation's mass under the stage law (summed over its decorations)
```

`Laps(source, budget=0.01, base=None, clock=None, charge=None, node_cap=None, step_cap=64, head_cap=4096,
walk_cap=2**24)` (`budget=None` with a `node_cap`: the cost mode) lives in `scfg.sweep.laps` with `ForcedLaw` and
`Ranges` (and the readers of the forced-stay, attainability and discovery bounds: `ForcedLaw.forced_stay_factors`,
`atom_bound`, `powered_sum`, `horizon_ceiling`, `density_bound`); its `Stage` has `ranges`, `switch`, `law`,
`reading`, `collision_reading`, `met`, `held`, `expected_nodes`, `steps`, `path`, `readings` (the stop test's
readings, one per setting read), `walks`, `candidates`, `skipped`, `capped`, `head_size`, `head_complete`,
`head_mass`, `seconds` and `note`. `Laps.reaches_a_cyclic_component` says whether a cyclic component is reachable from
the start. `python examples/laps.py --upto 70 --draw-upto 70` runs it on nine small grammars in under a minute
(without the two limits it is a long measurement) and writes one CSV row per stage (distinct derivations per draw and
per node, nodes per new derivation, ranges, switch, readings, head, search steps, walks and seconds, memory) and, with
`--extras`, the heaviest mass against the minimum beside the three proved bounds on it, the no-choice components'
collisions against `g_C / W_C`, the acyclic grammar's readings and the exact repeat fraction beside both readings on
the smallest grammars.

## Enumeration Sweep

The deterministic sibling of the two sweeps above: its "draws" are the derivations *in order*, by position, so nothing
repeats and no budget is needed. `EnumerationSweep(source, order="canonical", start=0)` yields the derivations at
positions `start + offset …` of the canonical order (by size, then canonically within a size; the work grows as the
square of the size, and `max_size`, 2^14 nodes by default, bounds it) or, with `order="probability"`, of the law's
most-probable-first order (its stopping test as for `scfg.enumerate`). `draw(count)` returns the next `count`
derivations (`Sweep.draw(count)` is the one draw at that count) and advances a cursor (`sweep.position`), `draw(count,
offset=k)` is a random-access read that leaves it, and a sweep at `start=k` yields what another's `draw(…, offset=k)`
yields. On a grammar with finitely many derivations, `total()` counts them, rule by rule and without listing a size,
and a position past the last is refused naming that count.

```python
from scfg.sweep import EnumerationSweep
from scfg.bases import DiversityBase

g = scfg.Grammar.from_text('S -> "a" S | "b"')
sw = EnumerationSweep(g)
sw.draw(3), sw.draw(3)                     # positions 0-2, then 3-5
sw.draw(2, offset=1000)                    # a random-access read; the cursor stays at 6
print(sw)                                  # <EnumerationSweep canonical order, start 0, cursor 6, infinitely many derivations>
finite = EnumerationSweep(scfg.Grammar.from_text('S -> A "c" | "d"\nA -> "a" | "b"'))
print(finite.total(), finite.draw(3))      # 3 derivations; asking for a fourth is refused with that count
p = EnumerationSweep(DiversityBase().build(scfg.Grammar.from_text('S -> "a" S | "b"')), order="probability", start=2)
print(len(p.draw(3)))                      # the law's third to fifth most probable derivations
```

## Measure

Every measurement reads the law from `(m, Γ̄, Γ̄(·))` and changes nothing. The common ones are methods;
all are functions in `scfg.measure`, and each takes `start=` (a rule name; default the start).

```python
from scfg import measure

p.visits()                    # {'expr': 1.62466, 'term': 2.29762, 'factor': 2.29762}: nodes per rule
p.expected_size()             # 6.2199: production applications per derivation
p.charge_mean()               # = Γ̄, by one linear solve
p.charge_variance()           # {'expr': 23.8966, ...}
p.entropy(), p.diversity()    # 4.4125 nats; its exp, 82.48
p.collision_probability()     # 0.11599: the chance two draws coincide
measure.expected_coinciding_pairs(p, 1000)   # C(1000, 2) · 0.11599, exactly
p.discovery_exponent()        # 0.8786: distinct derivations among N draws grow like N^0.8786

r = g.price(shares={"factor": [1.5, 1.2, 0.3]})
p.divergence(r)               # 0.1083: KL(p ‖ r), derivations drawn from p
r.divergence(p)               # 0.0681: the other direction differs
measure.renyi_divergence(p, r, 0.5)

x = p.cross_read(scfg.UnitCharge())   # p's law read in a second accounting
x.expected_charge             # the expected sizes under p's law
x.agrees                      # True: p's step charge is 1 everywhere, as the unit charge
```

| you want | function |
|---|---|
| visits per rule, per production; expected size | `visits`, `production_visits`, `expected_size` |
| mean, variance, covariance, cumulants of a per-production statistic (every order) and their sources | `statistic_mean`, `statistic_variance`, `statistic_covariance`, `cumulant`, `cumulant_source` |
| the row family of the solved charges: `ψ`, Lehmer means, the two divergences from the share row, its Rényi chord, power sums | `row_family`, `row_share_divergences`, `row_member_divergence`, `row_share_renyi`, `row_power_sum` |
| accumulated charge: mean, variance (at a cut pricing too, those of the whole derivation); row variance | `charge_mean`, `charge_variance`, `row_variance` |
| entropy (per row, per derivation), its ledger, diversity, varentropy | `row_entropy`, `entropy`, `entropy_ledger`, `diversity`, `varentropy` |
| code length and probability of one derivation | `surprisal`, `derivation_probability` |
| Rényi entropies and diversities; the logarithm of a diversity past the largest double | `renyi_row_entropy`, `power_mean`, `powered_sums`, `renyi_diversity`, `log_renyi_diversity`, `powered_matrix` |
| collisions among `N` draws (mean, variance); two laws' cross collision mass | `collision_probability`, `expected_coinciding_pairs`, `coinciding_pairs_variance`, `cross_collision`, `cross_collision_bracket` |
| how fast new derivations appear (twenty to sixty certified solves each; times in [SCALE.md](SCALE.md#the-slower-measurements)) | `pressure(p, beta, grading="node")`, `discovery_exponent`, `divergence_criterion` |
| where the surprisal per node concentrates (an interval containing the pressure's one-sided slopes at order one; a minute or more on a grammar of hundreds of rules) | `equipartition_interval` |
| two laws: divergence, per row, surprisal shift | `divergence`, `row_divergence`, `surprisal_shift`, `surprisal_shift_variance` |
| two laws: Rényi divergence and the order where it stays finite | `two_law_powered_sums`, `renyi_divergence`, `divergence_order`, `divergence_order_bound` |
| a law read in a second charge; exchange rate; entropy rate; cross-entropy (the code-length charge on any positive charge, `charge=None` the unit charge) | `cross_read`, `accumulated`, `exchange_rate`, `entropy_rate`, `code_length_charge`, `cross_entropy` |
| any of the above for the exact law, as `(lower, upper)` | `visits_bracket`, `expected_size_bracket`, `statistic_mean_bracket`, `statistic_variance_bracket`, `statistic_covariance_bracket`, `entropy_bracket`, `divergence_bracket`, `accumulated_bracket` |
| at which charges is this law the equal-share pricing? (a law with zeros is imported first and read on its support) | `infer_charge`, `candidate_charge` |
| the most varied law at an expected charge (tens of seconds on a grammar of hundreds of rules) | `max_entropy(g, c, charge=None)` |
| sibling mutual information of a corpus | `sibling_mutual_information` |

```python
found = measure.infer_charge(p)     # p is the equal-share pricing at found.charge
found.nonempty                      # True

law = measure.max_entropy(g, 8.0)   # the most varied law whose expected charge is 8
law.entropy, law.priced             # 6.14 nats, installed as the shares the chart reads off it
```

**Enclosures.** Every measurement above is a float reading. The `_bracket` readers return
`(lower, upper)` around the value for the exact law instead, read from the solve's checked bracket of
the solved charges (`cert.bracket`), through the probability bounds it gives; the widths shrink with
the bracket:

```python
measure.entropy_bracket(p)                 # (4.4125106123, 4.4125106123): around p.entropy(), a few 1e-12 wide
lo, hi = measure.visits_bracket(p)         # two maps around p.visits()
measure.statistic_variance_bracket(p, "size")   # around the variance of the size from expr, 23.8966
measure.divergence_bracket(p, r)           # around p.divergence(r), p's law read through its bracket
measure.divergence_bracket(p, r, bracketed="second")   # the same, r's law read through its bracket
```

The others: `expected_size_bracket`, `statistic_mean_bracket`, `statistic_covariance_bracket`,
`accumulated_bracket`. Each is one operator, `scfg.bracket.visit_weighted`, at one row reading; bring
your own as any object with `ends(grammar, rows)` returning lower and upper values per rule, read from
the probability bounds `bounds.lo`, `bounds.hi` (`scfg.RowEnclosure`):

```python
class Size:                                   # every node counts 1
    def ends(self, grammar, bounds):
        one = [1.0] * len(grammar.rules)
        return one, one

scfg.bracket.visit_weighted(p, Size(), g.start_index)   # around p.expected_size(), 6.2199
isinstance(Size(), scfg.RowEnclosure)         # True: the contract is the method `ends`, no base class needed
```

The `_bracket` readers are defined on every pricing, cut pricings included (there they read the
cut law). When the floats cannot make a check (a law within rounding of critical) they raise
`scfg.Undecided`; the coding law of `divergence_bracket(..., bracketed="second")` needs a lower bracket
end above zero, else `scfg.Refused`.

- **The discovery exponent** (Karlin's occupancy exponent) is the root of the pressure of the counting sequence in
  `[0, 1]`, by bisection; it is `0` when no cyclic component is reachable (finitely many derivations) or every
  reachable cyclic component is rigid.
- Powered sums (Rényi sums) are least solutions of positive polynomial systems, solved in logs by Newton's method
  from below, which also decides whether they diverge; every boundary (a pressure, an exponent, an
  order) is located by bisection to about `1e-12`, less near a critical law.

### The stage certificate

How fast does drawing from a pricing discover new derivations? `ν(x)`, the number of derivations of
probability at least `1/x`, grows like `x^β*`. The stage certificate is a finite
computation that proves a lower bound `ν(x) ≥ x^c` at one horizon `x`:

```python
c = p.stage_certificate(1e12)           # scfg.measure.stage_certificate(p, 1e12)
c.value                                 # 0.4306: nu(1e12) >= 1e12 ** 0.4306, certified
c.tuple                                 # the grid tuple that attains it (n=22, beta=1/2, ...)
c.qualifying, c.grid_bound              # 73000 qualifying tuples of at most 7208960
p.stage_certificate(100).value          # 0.0: no tuple qualifies at so short a horizon; it claims nothing
```

- It reads the size-stratum sums `S_n(β) = Σ_{|τ|=n} P(τ)^β` from the start on the widening grid
  (sizes `n ≤ N(x) = ⌊ln x / a_min(x)⌋`, orders `j/K`), filled by the size recursion from the
  row bounds of the solve's checked bracket (`source="bracket"`, the default): a lower array
  from the lower bounds and upper arrays from the upper ones, every sum, product and power rounded
  to the safe side (down for the lower array, up for the upper ones). Each grid tuple's error terms
  are rounded up, its value down; the result is the largest value, floored at `0`. So the
  bound speaks for the exact pricing output, not only its floats.
- `source="stored"` reads the stored rows instead (either way the rows are only read, never
  installed); `rounded=False` evaluates in plain floats, an estimate
  for comparison (here within `1e-13` of the certified value), not a certificate.
- The grid: `scfg.measure.WideningGrid()` (the default, `K(x) = max(2, ⌊ln ln x⌋ + 1)`,
  `a_min = 1/K`, `a_max = K`) widens with the horizon, so the exact floored certificate has
  `liminf_x cert(x) ≥ β*`; the returned value is at most `cert(x)` and tends to it as the bracket
  closes;
  `WideningGrid.fixed(K, a_min, a_max)` reads one grid at every horizon.
- Cost: the size strata (the coefficients of the size series) take at most `2N²‖G‖` sums and products per
  order (`‖G‖` the productions plus the references), `K + K(K+1)` orders; the tuples at most
  `N·K⁶·(⌊K(a_max − a_min)⌋ + 1)`, pruned by the window `(a + δ)n ≤ ln x`. At `x = 1e12` (`K = 4`,
  `N = 110`): 0.2 s on this grammar, 1.8 s on Java (344 rules), 13 s on PL/SQL (5208 rules). `K` steps to 5
  past `x ≈ 5e23`: at a fixed horizon the tuples grow like `ln x · K⁹` on the default grid, about 7 times
  more.

### More measurements

Every reading here measures and changes nothing; a law that enters is a share vector the chart reads off.

**The fringe decomposition** (the book's *Expected charge and visitation*). `measure.fringe` reads a statistic
summed over the subtrees at the nodes of one rule as visits times its mean, with the per-rule means supplied by
the caller or by the built-ins for the node count, the size and the charge; `measure.critical_order` reads the
critical order over every real order.

**The spine** (the book's *The spine: a unit of charge traced to its root*). Pick a unit of charge at
random and trace it to the root: the path is a Markov chain read in the pricing's own quantities.
`measure.spine_kernel(p)` returns its kernel (each production with probability `m_p/n_R`, stopping at a node
in proportion to its charge, moving to a reference in proportion to its solved charge), the killing rate
and its floor; `occupation`, `stopping_law`, `root_choice`, `depth_law`, `mean_depth` and
`trajectory_probability` read the chain. `measure.draw_charge_pointed(p, n, seed)` draws derivations with a
marked node by the spine (a draw, nothing installed) and `pointed_mean(p, F, n, seed)` estimates a mean
under the charge-pointed law with its standard error. A cut pricing is refused: its solved charges are the
expected charges of a piece.

**Moments and the row family** (the book's *Moments and cumulants*; *Entropy, diversity, powered sums,
collisions*). `measure.cumulant(p, k, statistic)` takes every order `k ≥ 1` (its sources by the
set-partition sum, `cumulant_source`), and `measure.row_family(p, xi)` is the member `ξ` of the exponential
family `m_p Γ̄(p)^ξ / Σ_q m_q Γ̄(q)^ξ` at every rule, with its cumulant function, its slope and its Lehmer
mean; the two divergences from the share row, the Rényi chord and the power sums read it
(`row_share_divergences`, `row_member_divergence`, `row_share_renyi`, `row_power_sum`).

**Counting sequence and discovery** (the book's *Counting sequence, pressure and discovery of one priced grammar*).
`measure.counting_function(p, x)` counts the derivations of probability at least `1/x`, exactly, at any horizon where there
are at most ten million to list, and
`discovery_bounds(p, N, beta)` brackets the expected number of distinct derivations among `N` draws between `(1 −
e⁻¹)` times that count and `N^β` times the powered sum. Per cyclic component: `component_radii` and
`component_pressures` (certified brackets), `dominant_component`, `component_spans` and `occupied_residues` (the
period of a component and the residues its sizes take), `legendre_entropy_interval` (an interval certified to contain
the entropy `h(β) = 𝒫(β) − β𝒫′_±(β)`, minus the Legendre transform of the pressure) and `stay_exponent_bound` (the
floor `β* ≥ 1 − ln(1/ρ_C)/ln(1/P_st)` at each reachable cyclic component).

**Discovery for forgotten images** (the book's section of that name). When the caller keeps only an image
of each derivation (its yield, a label sequence), `measure.distinct_images(draws, phi)` counts the distinct
images, `image_powered_sum(p, phi, beta, horizon)` brackets the image powered sum from below by enumeration
against the derivations' powered sum above it, `distinct_bound(p, N, beta)` bounds the expected distinct
images, `image_exponent_ceiling` is the discovery exponent (the ceiling, met when fibres are bounded), and
`fibre_bound` and `image_pressure` read the fibres and the image size strata to a horizon.

**The pressure as a spectral radius** (the book's section of that name; *Exact arithmetic and
the pressure*). `measure.pressure_bounds(p, beta)` encloses the pressure between the log spectral radii of
the lower and upper row bounds of the solve's bracket on the linear grammars (the grammars whose pressure is
`ln ρ(M_β)`), each end a Collatz–Wielandt vector; off the linear grammars it gives the lower end at order one only.

**The laws named by a property** (the book's section of that name). `measure.max_entropy_at_radius(g, r)`
is the most varied law whose mean matrix has spectral radius `r`, found by a local search with several
starts; it enters on its support as the share vector the chart reads off it. Its `certificate.kind` says what
is known of the maximum: `"local"` when the local conditions hold, `"global"` at `r = 0` when every acyclic
support was compared (up to 14 productions that reference their own component, or up to 5,040 orders of the
rules of the cyclic components, a component of seven rules), and `"none"` when nothing is certified: at `r = 0`
on a larger grammar the law is the best a search found, and near `r = 1` (from about `0.99999`) the floats may not decide
the conditions: the law still meets the radius, and its entropy is read to about eight digits.

**Visitation as one object** (the book's *Visitation as one object; the additive contract*).
`measure.law_visits(source, law)` reads the expected visits and uses of ANY proper law, infinite values
included and a supercritical law through the law conditioned on finishing; it reads a table and installs
nothing. `pointed_label_law` and `uniform_node_label_law` are the label of the marked node under the pointed
law and of a node drawn uniformly from a derivation.

**Production coverage** (the book's *Production coverage*). `measure.avoidance_mass(p, productions)` is the
probability that a derivation uses none of the given productions (`avoidance_masses` from every rule),
`use_probability` the chance a production is used, and `covering_time` the expected number of draws until
every given production has been used (inclusion–exclusion over `2^k − 1` solves, refused past `k = 14`
productions).

## Tune and estimate

Every move is an operation on shares (or on the charge) followed by a re-solve, so every result
prices safely. No move mixes, floors or smooths probability rows.

```python
r = g.price(shares={"expr": [1.6, 0.4], "factor": [1.2, 1.2, 0.6]})

scfg.mix(p, r, 0.3)                   # 0.3·p + 0.7·r on the shares: safe along the whole segment
scfg.moves.assemble({"term": r}, base=p)   # the row of term from r, the rest from p
r.shrink(0.2)                         # (1 − λ)·m + λ: every share at least λ
r.shrink(0.2, toward=p)               # toward another pricing's shares
r.temper(2.0)                         # the share softmax at temperature 2; infinity: equal shares
scfg.moves.to_logits(r)               # share logits (from_logits is the inverse)

r.escort(1.5)                         # the law raised to 1.5, renormalised, installed as shares
scfg.size_tilt(r, 1.05)               # P(τ)·1.05^|τ|, renormalised, installed as shares (refused at the radius of convergence)
scfg.geometric_mix(p, r, 0.7)         # normalised P^0.7 · R^0.3 on derivations, installed as shares
try:
    r.escort(0.3)
except scfg.Refused as err:
    print(err)                        # below the discovery exponent the powered sum diverges
```

The escort and the geometric mixture act on whole derivations, not row by row: the escort of `S -> S | "e"` with stay
probability `1/2` at power `2` stays with probability `1/4`. In both mixtures the number belongs to the first law:
`mix(p, r, 1)` and `geometric_mix(p, r, 1)` are `p`. `geometric_mix` takes every finite order: outside `[0, 1]` it
installs exactly where the order is interior to the interval where the two-law sum is finite, and refuses at its
endpoint (critical) or beyond. When the first law is the pricing output of a mask of the second's skeleton, the order
must be positive: it installs at every order in `(0, 1]`, and above one by the same interval rule.
`scfg.moves.escort_certificate(r, beta)` returns the escort's admission certificate — a margin `x > 1` and a vector
`b` that the tree operator at `x·P^β` maps below itself — for every `beta` above the escort's abscissa of convergence
(the discovery exponent), and refuses at, below or within rounding of it (within rounding: `scfg.Undecided`).
`scfg.moves.charge_gradient(r, coefficients)` is the gradient of `Σ_R a(R) Γ̄(R)` in the share logits (one adjoint
solve); `charge_jacobian(r)` the whole matrix. The second order is in [Second-order tuning](#second-order-tuning).

`scfg.tune` steps toward solved charges that you name, at every rule, by moving the shares alone; every round is a
pricing, so stopping early is safe:

```python
run = scfg.tune(p, {"expr": 8.0, "term": 4.0, "factor": 2.0})
run.converged, run.reason, len(run.rounds)     # True, 'residual below tolerance', 8
run.priced.solved_charge                       # {'expr': 8, 'term': 4, 'factor': 2}
```

To know beforehand whether solved charges can be met, ask `scfg.solved_charge_targets` ([Targets](#targets)).

The size tilt at `x` is chart-defined below its radius of convergence `x_P = e^{−𝒫(1)}` and refused at
and beyond it; at the flat base it is the flat law at `x_U x`. Below `x_P` its expected size is
continuous in `x`, and strictly increasing unless every derivation has one size (I.37(e)).

**Estimating from complete derivations:**

```python
corpus = r.sample(2000, seed=1)
fit = scfg.estimate(g, corpus)                       # plug-in: counts read off by the chart
fit.priced                                           # the fitted pricing (shares close to r's)
fit.masked, fit.pruned                               # productions never seen are masked; orphaned rules
scfg.estimate(g, corpus, scfg.PlugIn())              # the default estimator, named
scfg.estimate(g, corpus, scfg.Pooled())              # pooled subtree charge: no linear algebra
scfg.estimate(g, corpus, scfg.WithPrior(50, base=p)) # 50 derivations' worth of p's expected uses
scfg.Corpus(corpus, omega=[1.0] * len(corpus))       # weighted derivations
scfg.mix(p, fit, 0.1)                                # 0.1·p + 0.9·fit: moves take an Estimate wherever they take a pricing
```

An estimator is a `scfg.ShareEstimator`: one method `shares(base, corpus)`, counts in, a closed share
vector out (each rule's row summing to its production count, a zero a mask); `PlugIn`, `Pooled` and
`WithPrior` are three, and your own subclass is passed the same way:

```python
class HalfWay(scfg.ShareEstimator):
    """Halfway, in shares, from the base to the plug-in fit: no production is masked."""
    def shares(self, base, corpus):
        return 0.5 * base.shares.array + 0.5 * scfg.PlugIn().shares(base, corpus)

scfg.estimate(g, corpus, HalfWay()).masked           # ()
```

A corpus with no derivations says nothing: the fit is the base, unchanged, and nothing is masked. In any other corpus a
production of a visited rule that is never used has share zero, which is a mask: the fit is priced on the
surviving productions, and `fit.change.undo()` puts the masked ones back. A mask renumbers the productions of the
rules it alters, so the trees are carried over before they are read on the fit:
`scfg.structure.carry_corpus(fit.change, trees)` (`fit.change` is always a `Change`; where nothing was masked it
returns the trees as they are). A face whose support fails
the gate is refused (`Refused`, with the gate's reason). An installed face is the limit of nearby
pricings only when its support is productive on the whole skeleton. A face can pass the gate by
pruning an orphan that is not productive on its own: on `S -> A | "b"`, `A -> A "c" | "d"` with `S -> A` and
`A -> "d"` unseen, the fit prices `S -> "b"` and prunes `A`, while along nearby interior share vectors
the solved charge at `A` diverges. That face is a wall, not a limit. `fit.pruned` lists the orphans of
both kinds.

**EM** takes your count function (the E-step), a function from the current pricing to the expected production counts
given your observations (for strings, `scfg.parse_by_theorem.sentence_counts`, by the span or the yield
route, [below](#the-span-form-parsing-by-theorem); your own function for other observations); counts must
conserve flow:

```python
from scfg.estimation import complete_counts, em

run = em(p, complete_counts(corpus), rounds=5)       # every round a share vector, priced subcritical
run.priced, len(run.rounds)
```

The fit never falls; at a strictly positive limit point the fit converges to the fit there, and, from
a fed start, the rounds converge to any strictly positive limit point that is isolated among the
strictly positive fixed points. Convergence on a
ridge of fixed points or toward a face is OPEN.

**The MAP round and the generalised round.** A prior is a base pricing and a strength, read as counts: that many
derivations' worth of the base's expected production uses, added to each round's guessed counts and read through the
share map as the guesses are. The strength is on the scale of the counts it is added to: `complete_counts` counts
every tree once, so 10 there is ten trees, while `fibre_counts` and `sentence_counts` divide by the total weight of
the observations, so ten of `n` observations is `10 / n` (or `fibre_counts(..., normalise=False)` and 10). The
strength is weighed against the total weight of your count function: `complete_counts` counts every derivation once,
so 10 beside 600 derivations is a light prior; `fibre_counts` and `sentence_counts` scale their weights to sum to one,
so there the same prior is `10/600`. Every MAP round is a strictly positive share vector (no mask, no floor), rules
the observations never visit carry the base's output exactly, and the augmented fit (the fit plus the prior's term)
never falls; on finite observations every round's rows stay above a bound fixed by the prior and the largest observed
derivation, so every limit point is strictly positive. The prior conserves flow, so it never tips a grammar out of the
safe zone, where a uniform pseudo-count can: on `S -> S S S | "a"` with the observation `a`, one pseudo-count per
production fills the row `(1/3, 2/3)`, whose mean is exactly one. A damped, averaged, smoothed or partial round is
OFFERED WITH THE CHECK `Q_m(m′) ≥ Q_m(m)` — the candidate scores the guessed counts at least as well as the current
shares — and then its fit rises too; a candidate that fails is reported, not taken. A partial round is taken in
shares: the plain round's share rows on the chosen rules, the current share rows elsewhere. It is a share vector, so
its pricing is always subcritical (no sign check), and it is offered with the same check. No probability rows are
spliced: a splice of two subcritical laws need not be subcritical. An estimate reads data only as counts.

```python
from scfg.estimation import map_em, offer_mixture, offer_partial, generalised_em

count_fn = complete_counts(corpus)            # your count function; it may read its fit (log_fit), as this one does
run = map_em(p, count_fn, rounds=5, strength=10, prior=p)   # run.fits: the augmented fit LL^pr per round
counts = count_fn(p)                         # the guessed counts at p
o = offer_mixture(p, counts, 0.9)            # (1 − 0.9)·m⁺ + 0.9·m, with the check
o.accepted, o.q_current, o.q_candidate, o.reason
offer_partial(p, counts, ["term"])           # the partial round in shares, with the check
generalised_em(p, count_fn, rounds=5, propose=lambda cur, n, step: offer_mixture(cur, n, 0.5, step=step))
```

**Certified decisions** on an outside environment (an unknown law seen only through samples): from the
expansion counts of its samples, decide with confidence `1 − δ` whether it can be imported — and then enclose its
share vector — refused as supercritical, or neither (VI.13). The protocol says how the samples were taken:
`"capped"` (the default) drives an outside generator expansion by expansion, at most a cap of expansions per
derivation, the truncated derivations keeping their counts; it assumes nothing of the environment and can refuse.
`"complete"` reads complete derivations, so it assumes the environment finishes and cannot detect a supercritical
one: it imports or abstains, never refuses.

```python
from scfg.estimation import counts, decide

seen = counts(g, corpus).array
dec = decide(g, seen, charge=scfg.UnitCharge(), delta=0.05, protocol="capped")
dec.verdict, dec.reason                              # "import" | "refuse" | "abstain"
dec.share_lower, dec.share_upper                     # on import: a certified enclosure of the environment's shares
```

### The natural domain: where a table of log-weights lies

A table of log-weights `θ` (one real number per production) names the law `exp⟨θ, N(τ)⟩/Z_s(θ)` wherever its tree
total `Z_s` is finite. `scfg.domain` reads such a table and says where it lies: outside (`Z_s = ∞`), in the interior
(the named rows are safe), on the boundary (critical), with the total and the named rows. It measures; the one law it
hands back, the slice tilt, enters by the chart like every named law. The point's rule potentials are read by
`gauge_potential`, `normal_form` and `quotient_dimension`.

```python
from fractions import Fraction
from scfg import domain

b = scfg.Grammar.from_text("S -> S S | ε")
bp = b.import_probabilities({"S": [0.25, 0.75]})
domain.classify(b, bp.probabilities).kind          # 'interior': ln P names P itself, Z = 1
domain.classify(b, [0.0, 0.0]).kind                # 'outside': weights (1, 1) diverge
line = scfg.as_line("size_tilt", bp)               # ln P + (ln x)·𝟙, read at x
line.end(1).value, line.exit().upper.kind          # (1.1547, 'critical'): x = 2/√3, a boundary point in D_s
domain.classify(b, line.table(2 / 3 ** 0.5), rows=[Fraction(1, 2)] * 2).total   # 1.7320508 = √3: the exit point lies in the gauge orbit of (1/2, 1/2)
scfg.as_line("escort", p).end(-1).value            # 0.8786: the escort's line leaves at the discovery exponent
ends = scfg.line_exit(b, bp.probabilities.log, [1.0, 0.0])   # any line: here only the weight of S -> S S moves
ends.interval, ends.upper.kind                     # (-inf, 0.2877), 'critical': up to ln(4/3), where its weight is 1/3
scfg.slice_tilt(p, "size", 0.05)                   # P(τ)·e^{0.05|τ|}, normalised, installed as shares
domain.gauge_potential(b, bp.probabilities, bp.probabilities.log + domain.potential_shift(b, [0.3]))   # {'S': 0.3}
```

`classify` decides the interior and the outside on certified verdicts; the boundary has no float
certificate (a double root), so it reads `undecided` there unless the table is given as an exact row table
(`rows=`), or as a point of the gauge orbit of one. `line_exit(grammar, θ0, v)` brackets both ends of a
line through an interior table and says what happens there (`none`, `diverges`, `critical`; the kind is
certified on a linear grammar and read from the components' radii on a branching one). Where no end is found
and none can be excluded the kind is `undecided`, the end's `t` is `nan`, and `certified_interval` stops at the
last parameter that was certified.

### Split–merge training in shares

Split a grammar into copies, train the copies by EM in shares on what was seen, measure, and merge back. A
*refinement* (`scfg.structure.Refinement`) is a grammar with a forgetting map onto yours: copies of rules
(`duplicate`, `split`) or a value at every node (`annotate`; the start keeps one value). A treebank tree observes
its *fibre*, every annotated tree that forgets to it, and the fibre count function counts the expected uses of every copy's
productions by dynamic programming over the tree's fixed shape (never by listing the fibre). The *refined shares*
price the refinement to the uniform refinement of your pricing (each copy's production over `p` gets
`P(p|R)/k`), so a split loses no fit. The *merge back* is one EM M-step on your grammar at the forgotten law's
expected uses: exact when the copies agree, otherwise the closest pricing, with the *spread* of the copies (a
closed-form upper bound on the divergence from the forgotten law) and the fit before and after. A share mixture of
the copies' rows is offered too, and is never closer.

```python
from scfg.estimation import em, fibre_counts, merge_back, mixture_merge, refined_shares
from scfg.structure import Refinement, carry_corpus

g2 = scfg.Grammar.from_text('''
    S  -> NP VP
    NP -> "d" N | NP PP
    VP -> "v" NP | VP PP | "v"
    PP -> "p" NP
    N  -> "n" | "m"
''')
trees = g2.price().sample(60, seed=1)               # a treebank: complete derivations of G
fit = scfg.estimate(g2, trees)                      # the plug-in fit: a production no tree uses is masked
base = fit.priced                                   # the plug-in pricing of G
trees = carry_corpus(fit.change, trees)             # the trees on its grammar: a mask renumbers a rule's productions

split = base.annotate({"NP": 2})                    # every NP node gets one of two values
ref = Refinement.of(split)                          # the forgetting map, checked to be a refinement
rs = refined_shares(base, ref)                      # rs.priced: the uniform refinement; rs.tied: the closed form
count_fn = fibre_counts(trees, None, ref)           # each tree observes its fibre (weights: equal by default)
count_fn.log_fit(rs.priced)                         # the base's fit on the trees: a split loses no fit

# from the refined shares the copies stay exchangeable; a share mixture starts them apart
start = scfg.mix(rs.priced, split.grammar.price(shares={"NP_1": [2.0, 0.5, 0.5], "NP_2": [0.5, 1.25, 1.25]}), 0.7)
run = em(start, count_fn, rounds=20)                # EM in shares on the refinement; the fit never falls

mb = merge_back(run, ref, base_shares=base, data=count_fn)
mb.priced                                           # the merged pricing of G
mb.agree, mb.spread                                 # do the visited copies agree? the spread of the copies
mb.fit_before, mb.fit_after                         # on the trees: the refinement's, the merged pricing's
mb.divergence_bounds                                # (excess, spread): KL(forgotten law ‖ merged) lies between
mixture_merge(run, ref, base_shares=base).excess    # a share mixture of the copies' rows: its excess is ≥ 0

four = base.annotate({"NP": 4})                     # forgetting only some values: four onto two
partial = Refinement.by_rules(four.grammar, split.grammar,
                              {"NP_1": "NP_1", "NP_2": "NP_1", "NP_3": "NP_2", "NP_4": "NP_2"})
refined_shares(run.priced, partial).priced          # split the trained two-value pricing again
```

The witness that copies which disagree forget to no pricing: on `s -> A A`, `A -> a | b` with `A` given two values
whose rows are `(9/10, 1/10)` and `(1/10, 9/10)`, and `s` drawing its four copies at `(2/5, 1/10, 1/10, 2/5)`, the
forgotten masses are `173/500, 77/500, 77/500, 173/500`,
and every pricing of `s -> A A` makes `P(aa)·P(bb) = P(ab)·P(ba)`:

```python
w = scfg.Grammar.from_text('s -> A A\nA -> "a" | "b"').price()
two = w.annotate({"A": 2})
fine = two.grammar.import_probabilities({"s": [0.4, 0.1, 0.1, 0.4], "A_1": [0.9, 0.1], "A_2": [0.1, 0.9]})
mb = merge_back(fine, two, base_shares=w)
mb.priced.probability("A", 0), mb.spread            # 0.5, 0.7361
mb.divergence_on(scfg.enumerate(w, 0, 4))           # (0.0757, 1.0): exact, the four trees carry all the mass
```

Annealed and Viterbi rounds on a refinement are not wrapped; on sentences they go through TARGET
(`scfg.from_expected_counts`) at measured counts ([Annealed and Viterbi EM](#annealed-and-viterbi-em-by-target)).
### More estimation: efficiency, pseudo-shares, corners

(The book's *Normality and efficiency*, *Smoothing and EM in shares*, *Lexicon and certified
decisions under sampling*.) `scfg.estimation.fisher_information(p)` and `limit_covariance(p, estimator)`
give the Fisher information in share coordinates and the limiting covariance of the plug-in and the pooled
estimators; `PseudoShares(masses, base, inner)` is the pseudo-share estimator, a share mixture per rule, so
a strictly positive share vector; `local_round(current, law)` is the local round of EM at any law of the
caller's (a corpus, a pricing, a span form or a constraint); `corner_operators(grammar, box, charge)` are
the corner operators behind a certified decision, and `share_enclosure` the enclosure they give.

### Second-order tuning

(The book's *Safe moves*; *Tuning in share and emphasis coordinates*; *TEMPER and
ADAPT*.) `scfg.mix(p, q, 0.3, charges=True)` mixes charges and shares together (one skeleton, one arm), and
`moves.shrink_bound` is the charge-aware bound behind a shrink. `moves.statistic_gradient`,
`statistic_jacobian`, `fisher_metric` (in share logits, local share coordinates or emphasis coordinates),
`charge_hessian` and `moment_hessian` are the derivatives; `moves.jacobian_conditioning` the conditioning of
the residual Jacobian with its factors; `emphasis_gradient` and `null_emphasis` the emphasis coordinates (an
emphasis is a charge: `p.recharge`). `scfg.tune(p, target, method="lm")` steps toward a solved-charge
target by Levenberg–Marquardt, Gauss–Newton or Newton in share logits; every iterate is a re-solved pricing,
and the run reports each iterate's objective, damping and radius bound.

## Targets

Ask for a law by what its derivations do on average. The answer is a share vector read off the chart,
or a refusal that says why.

```python
from scfg import Expect

p.with_expected_size(15)                                       # the one-line recipe
cond = Expect(("factor", 2)) >= 1                             # a scfg.Condition: expression, sense, bound
ans = scfg.count_conditions(p, [cond, Expect("term") <= 4])
ans.priced, ans.multipliers, ans.divergence                    # the closest law meeting them
ans.duality_gap()                                              # the answer checked at its multipliers

t = scfg.solved_charge_targets(g, {"expr": 9.0, "term": 4.0, "factor": 2.0})
t.attainable                                                   # a scfg.ChargeTargets: per-rule interval check, no solve
t.member(p)                                                    # the member closest to p

uses = scfg.measure.production_visits(p)
scfg.from_expected_counts(g, uses)                             # the one pricing with these expected uses
scfg.from_frequencies(g, uses.array / uses.array.sum())        # the same pricing from node frequencies
```

- Conditions are linear in expected uses from the start: `Expect(("term", 0))` (a production),
  `Expect("term")` (visits to a rule), `Expect.total_size()`, `Expect.total_charge()`, their sums and
  multiples, compared with `<=`, `>=`, `==`. Conditions `p` already meets return `p`, multipliers `0`.
- Conditions only a closed share vector (a zero share) can meet are answered on the peeled skeleton:
  the forced zeros are masked round by round, each round backed by a certificate (`ans.chain`), the
  orphans pruned (`ans.pruned`); `ans.shares` is the closed share vector, `ans.priced` its pricing.
- Infeasible conditions raise `RefusedConditions`; `.chain` holds one certificate per round of the
  peel (usually one), each with `.verify()`; no law on derivations meets them. The certificates
  are checked in exact arithmetic, at the coefficients and bounds as the doubles hold them. Where neither a law
  nor a certificate is found in floats (an expected size of `1e13`, say), `SolveFailed` says so and claims nothing.
- `from_expected_counts` refuses counts that break flow, naming the rule. `from_frequencies` refuses
  frequencies that do not balance at a rule other than the start, naming it, and a balanced target
  whose root mass `a_f` is zero (the singular point: approached only as the size diverges) or negative (the
  start referenced more often than it is used: no law has these frequencies); otherwise the expected size is
  `1/a_f`. Both refuse a count that is negative, infinite or NaN, naming the production.

**How large can it be?** `scfg.linear_objective` answers a question about all laws under the conditions, with no law
installed: the largest value of a combination of expected uses, and whether a law attains it (VI.41).

```python
best = scfg.linear_objective(g, Expect(("factor", 2)), [Expect.total_size() <= 15])   # a scfg.LinearObjectiveReading
best.value, best.attained              # 4.0, True: at most four pairs of parentheses on average at an expected size of at most 15
best.anchored[("factor", 2)]           # 4.0: expected uses that attain it, some of them zero
scfg.from_expected_counts(g, best.anchored).expected_size()     # 15.0: the law with those uses, on the productions it uses
```

Such an optimum sits on the boundary, with productions masked. For a law that uses the whole grammar, ask for the
closest one under the conditions instead (`count_conditions`).

## Change structure

Change the skeleton; the new grammar is charged by the same family, handed shares and re-solved.
Every change returns a `Change` (`.priced`, `.record`, `.correspondence`, `.pruned`, `.undo()`).
A change of one grammar is a method of the pricing; a change of two is a function `scfg.<verb>`. Behind
each verb is a `scfg.StructureChange` (`scfg.structure.Mask([("factor", 1)]).apply(p)` is `p.mask(("factor", 1))`).

```python
from scfg.structure import Add, Block, Equal, Law

c = p.mask(("factor", 1))              # forbid a production (one (rule, i), or a list of them)
c.undo().priced                        # the way back: here, at Keep(), the original pricing, shares and all

more = Add("factor", ["-", scfg.Ref("factor")]).apply(p)   # a production more, factor -> "-" factor: the last row of its rule
more.priced.probability("factor", 3)   # 0.1534: it enters at share one, the others keep their shares
more.undo().priced                     # p again

p.mask(("factor", 1), shares=scfg.Keep())   # the default: the old shares, each altered row rescaled
p.mask(("factor", 1), shares=Law())    # the old law given the mask
p.mask(("factor", 1), shares=Equal())  # equal shares
p.mask(("factor", 1), shares={"factor": [1.5, 0.5]})   # your shares on the new skeleton: scfg.Given({...})
# a mask that leaves a rule with no finite derivation is refused; scfg.structure.Restrict([(rule, i)]).apply(p)
# deletes that rule too, with every production that references it
isinstance(scfg.Given({"factor": [1.5, 0.5]}), scfg.SharePolicy)    # True, as Keep(), Law() and Equal() are
isinstance(scfg.structure.Mask([("factor", 1)]), scfg.StructureChange)   # True: what p.mask applies

p.duplicate("factor", "parent")        # split a rule by its parent rule ("ref": by occurrence)
p.merge()                              # the coarsest merge of twin rules (same bodies, in order: same words)
d = next(d for d in p.sample(20, seed=1) if d.children)
p.lift(Block.from_derivation(d, depth=1))   # one new production: a block's root to its frontier
p.annotate({"term": 2})                # latent values on a rule
p.factor(("expr", 0), [0, 1])          # move two references to a fresh rule
p.group("factor", [0, 1])              # gather two productions under a fresh rule
p.inline(("expr", 1), 0)               # replace a reference by each production of its rule
p.eliminate_units([("expr", 1), ("term", 1)])   # inline unit productions; one Change, .steps inside
```

**Shares across a change** (`shares=`, a `scfg.SharePolicy` or a share vector): `Keep()` (the default) carries the old
shares by the change's keep rule — survivors keep their proportions, a copy takes its original's row, a lifted
production enters at share one — each altered row rescaled to its production count. `Law()` installs the shares at
which the new grammar draws the old law carried across; a change that has none (a lift, a merge of rules whose rows
differ) refuses with the reason. `Equal()` is equal shares; a plain share vector is yours (`Given(...)`). A composite
of changes (`Steps`, `eliminate_units`, `binarize`) hands KEEP and LAW to every step (LAW: the second step's law
vector taken at the first's); `Equal()` and a given vector apply to the final skeleton, the steps before it at
`Keep()`.

**Charges across a change.** A family charges each new production on its own content: a copy has its
original's value, a lifted production is charged on its frontier. A fixed charge (after `recharge`)
is carried production by production; a production with no original takes its value from
`new_charge={(rule, i): value}` (or a function of the new production), and without it the change is refused,
naming that option. `new_charge` is refused under a family, and so is a key that names no new production.
An undo needs none: the record holds the charges it gives back. A product's
pair production is charged the sum of its two factors' charges, under every pair of families: at the
step charge on both this is the step charge of the pair, otherwise the sums are installed as a fixed
charge; a component-supplied family re-bases on the product.

**Bigger changes:**

```python
from scfg.structure import HeightAutomaton, SizeWindow

q = scfg.Grammar.from_text('n -> "0" | "1" n').price()
scfg.union(p, q)                       # a fresh start "union*" over both (equal start shares)
scfg.union(p, q, mixture=[0.3, 0.7])   # the model average: start shares read off the mixture
scfg.compose(p, q, "factor")           # every factor is now an n
scfg.product(p, p, shares=Law())       # the product along the identity; Law(): the product of experts

windowed = p.constrain(SizeWindow(5, 20), shares=Law())   # p's law given 5 <= size <= 20, as shares
p.acceptance_probability(SizeWindow(5, 20))        # 0.51: the chance a draw of p is accepted
p.depth_limit(4)                       # grow: height at most 4, a node without children has height 1 ("full": every leaf at height 4)
p.exact_depth_limit(4)                 # p's law given height at most 4
from scfg.structure import Constrain, ProductAutomaton
both = p.constrain(ProductAutomaton(SizeWindow(5, 20), HeightAutomaton(6)), shares=Law())  # both at once
again = Constrain(HeightAutomaton(6)).apply(windowed, shares=Law())   # in sequence: the same constraint
again = windowed.priced.constrain(HeightAutomaton(6), shares=Law())   # the same, from the priced grammar
p.ramped(4, 6)                         # the union of the depth limits at 4..6, as one Change from p
```

A constrained grammar has a new start rule above the old one, so its derivations and its expected size count one node more
than those of `p`; `windowed.back(t)` is the derivation without it.

A mask removes productions; a very large re-charge does not (see [Price it](#price-it)).

**A condition of your own** is a `scfg.Automaton`: a finite set of states, the state of a node from its production and its
children's states, and which states are accepted.

```python
class Nesting(scfg.Automaton):
    """How deep the parentheses nest, counted up to one past `most`; accepts the derivations that stay within `most`."""
    def __init__(self, most):
        self.most = most
    @property
    def states(self):
        return range(self.most + 2)
    def step(self, production, child_states):
        deep = max(child_states, default=0) + ("(" in production.content.tokens)
        return min(deep, self.most + 1)
    def accepts(self, state):
        return state <= self.most

p.acceptance_probability(Nesting(1))                     # 0.984: most draws nest at most once
flat = p.constrain(Nesting(1), shares=Law())             # those only, at p's odds
flat.priced.expected_size()                              # 6.96: 5.96 nodes on average, and the new start rule above them
```

- **Never refused:** lifts, duplications, merges of twins (rules with the same bodies in order, up to the merge;
  `ordered=False` compares how often a body references each class, and may then reorder words),
  factor, group, inline, union, composition. **Refused with the reason:** a change whose result fails the
  gate (a mask that leaves a rule not productive), a product with no synchronised pair, a constraint no
  derivation meets, a depth limit no derivation meets, `eliminate_units` on a unit cycle.
- **Undo.** An undo applies to the very grammar its change made: undo several changes in reverse order. An undo is
  itself a `Change`, and undoing it applies the change again.
  `c.applied_to()` is the original pricing, whatever the policy. Round trips at `Keep()` return the original skeleton,
  charge and shares, and the original solved charges and probabilities to the solve's tolerance (exactly in exact
  arithmetic; after `Law()` or `Equal()` the undo returns the skeleton and the charge with other shares): mask/unmask,
  duplicate/merge, lift/mask, annotate/forget, factor or group/inline (the original skeleton itself when the
  references or productions moved are consecutive, else the same grammar with that body or that rule in another
  order), union/select, compose/cut, and product, constraint, depth limit back to their source. Factoring references
  that are not neighbours puts them side by side, so the grammar spells its words in another order.
- **A union's mixture** (or `start_shares=`) is a share choice for the fresh start's row only; every
  other row is what the policy hands on: at `Keep()` each summand's own shares, or, when every
  summand carries the same one of the package's own bases, that base recomputed on the union (the
  flat base's parameter is then the union's). The whole is one share vector, so it is safe; the mixture is over the summands
  as priced in the union.
- **An automaton** (`scfg.Automaton`) declares its finite states as `states` beside `step` and
  `accepts`: `constrain` at `Keep()` hands each copy of a production with `r` references
  `1/|states|^r` of its share, and refuses an automaton whose `states` misses a state it reaches.
- **Constraints compose** (VII.44): two constraints in sequence are one constraint, by the
  product automaton `ProductAutomaton(A, B)` (states the pairs, accepted when both accept). Apply the second
  to the first's `Change` (`Constrain(B).apply(first)`): it reads `B` on the constrained grammar
  (`read_on(B, first)`: each copy read back to its source production, the fresh start passing its child's
  state). Below the fresh roots both routes have the same skeleton up to renaming, the same accepted
  derivations, and at `Law()` the same conditional share vector; the iterated route has one more fresh
  layer. `windowed.priced.constrain(B)` composes the same way, whichever route made the constraint
  (`p.constrain(A)` or `Constrain(A).apply(p)`, or a re-pricing of that skeleton: other shares, a
  re-charge); pass `literal=True` to read `B` on the constrained grammar's own productions (a size window
  then counts the fresh root).
- `scfg.structure.tree_map(change, d)` carries a derivation across a merge; every change carries derivations
  both ways with `Change.forward(d)` and `Change.back(d)`, whatever its
  height; a union's `forward(d, summand=k)` takes a derivation of its summand `k`, and that of `p.ramped(...)` a
  derivation of `p` (in the lowest limit that keeps it, or in limit `summand=k`);
  `rejection_sampler(p, automaton)` draws the constrained law by rejection.
- **Measurements beside a change.** `scfg.structure.annotation_measure(p, {"term": 2}, shares=Equal())`
  reports, for an annotation, the divergence of the policy's law from the law-keeping law (nothing is
  installed, no share vector is handed back: the law-keeping pricing is `p.annotate({"term": 2},
  shares=Law())`).
  `lift_divergence_bounds(p, p.lift(blocks))` reads the base law through a lift: `forward`, the bound on
  the divergence of `p` from the pushed-back lifted law, and for the other direction the two computable
  bounds `lower = max(Δ, 0)` and `crude_upper = Δ + ln(1+|B|)·𝔼|ex τ|`; the exact value between them is
  not computed. `selection_radius(c.priced)` is the selection bound `ρ_sel` above the lift ceilings, at the
  shares the lift handed on (or any given vector), from the skeleton and the shares alone; the radius
  `ρ(M)` below the ceilings is `c.priced.spectral_radius()`.
  `summand_divergence(u, i)` reads a union `u = scfg.union(p, q)`: the divergence `−ln ν_i` of summand
  `i`'s law, through the root the union prepends, from the whole's, `ν_i` the whole's start-row
  probability of that summand. `context_divergence(c)` reads a composition `c = scfg.compose(p, q, "factor")`:
  the two context laws above the substituted rule (`context_law(p, rule, held_value)`: `p` with the rule
  frozen as a leaf holding the given value), at the composed value `Γ̄_q(start)` and at `p`'s own `Γ̄_p(rule)`,
  and the divergence between them, finite, and zero when the charges agree and the two values are equal. On a cut
  pricing (the Diversity charge and the other component charges) each law is read on its own cut.
- **More of a change** (the book's *The emphasis of a change; the measurements of a change*, *The shares a
  change hands on*, *The recorded change: one contract*, *Factoring a production through a fresh rule*,
  *Union, composition, constraint, depth limit*, *The exact depth limit; the lift budget's ceiling*).
  `Change.emphasis()` reads a change's emphasis per corresponding pair (`structure.recharge_emphasis`,
  `expansion_neutral_emphasis` for a lift); `Change.forward(τ)` and `Change.back(τ′)` carry derivations across
  every change (`structure.expand`, `embed`, `carry_corpus`); `Change.altered` and `unaltered_rules` name the
  rules whose rows a change may move. Further changes: `structure.Restrict` (delete productions, refused only when
  the start is lost; undone by `ReinstateRestriction`), the primitives `Add`, `Graft`, `Reroot` and a `Word`
  of them, `structure.binarize(p)` (factor every production to at most two references), and
  `structure.subset_automaton` (determinisation, for CONSTRAIN).
  `structure.expected_rejection_cost(p, automaton, cost)` (also `ConditionalLaw.expected_rejection_cost`) is
  the expected cost of drawing a conditional law by rejection, and
  `structure.budget_ceiling(p, blocks, max_order)` the lift budget's ceiling.

### Conditions on the words: the yield automaton

Every regular condition on the words is a constraint automaton. A production's *body* is its tokens and references in
order, and the *yield* of a derivation is the token word read off the bodies (`d.tokens`). A *token automaton*
(`scfg.TokenAutomaton`) is a deterministic finite automaton on tokens; the *effect* of a word is what running the
token automaton over it does to each token automaton state. The *yield automaton* `YieldAutomaton(grammar, bodies,
token_automaton)` gives each subtree the effect of its yield ("what my yield does to the token automaton"): at a
production it composes the body's tokens with the children's effects, and it accepts when the effect takes the token
automaton's start to an accepting state. So a derivation is accepted exactly when the token automaton accepts its
yield, and everything an automaton does applies to it verbatim: CONSTRAIN (`pricing.constrain`), its acceptance
probability, rejection, the product with another automaton, and the drawers. `bodies=None` reads the grammar's own
bodies; `YieldAutomaton(grammar, token_automaton)` says the same.

The instances are constructors of the token automaton: `TokenAutomaton.sentence(w)` (one sentence: the accepted
derivations are the parses of `w`, the string observation), `prefix(u)` (the yield starts with `u`; the
end state absorbs), `token_window(a, b)` (between `a` and `b` tokens), and `from_dfa(states, start,
transitions, accepting)` for any regular pattern.

```python
from scfg import Drawer, TokenAutomaton, YieldAutomaton
from scfg.structure import Law

e = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"').price()
w = ["x", "+", "x", "*", "x"]
words = YieldAutomaton(e.grammar, None, TokenAutomaton.sentence(w))
e.acceptance_probability(words)            # P_m(w): the probability of the sentence, summed over its parses
parses = Drawer(e, words)                  # the posterior over the parses of w, drawn exactly (top-down)
parses.draws(3, seed=1)                    # three parses of w
parses.law.divergence()                    # the surprisal -ln P_m(w): what conditioning on w costs
posterior = e.constrain(words, shares=Law())   # the same posterior installed: CONSTRAIN's conditional shares

starts = YieldAutomaton(e.grammar, None, TokenAutomaton.prefix(["x", "*"]))
Drawer(e, starts).draws(2, seed=2)         # completions of the prefix "x *"
short = YieldAutomaton(e.grammar, None, TokenAutomaton.token_window(3, 7))
e.constrain(short, shares=Law())           # the law given 3..7 tokens
words.reachable_effect_count               # the reachable effects: the effects some subtree's yield has
```

- **Drawn or installed, as the call selects.** `Drawer(pricing, yield_automaton)` draws the conditional
  law through the labelled-copy door (state masses over the live effects and per-body suffix tables; no
  product built, nothing installed); `pricing.constrain(yield_automaton, shares=Law())` installs the
  conditional share vector that CONSTRAIN reads off the chart. A sentence the grammar cannot spell is
  refused by both. Nothing edits a probability: the automaton selects an event and the pricing does the
  rest.
- **Size, per instance, never carried across.** The reachable effects are the effects of the yields of the
  grammar's derivations (`reachable_effects()`, `reachable_effect_count`): at most `n(n+1)/2 + 2` for a sentence of `n`
  tokens whatever its repeats, `|u|(|u|+1)/2 + 2` for a prefix `u`, `b + 2` for a token window, and
  at most `|K|^|K|` for a token automaton of `|K|` states, which three tokens acting as a cycle, a swap and a
  collapse attain on `S -> S S | a | b | c`. CONSTRAIN builds its product over these states.
- A condition on the words and one on the structure compose by `ProductAutomaton` (drawn by rejection).
  The window at the caller's own odds takes the same `event=` conditions as a drawer, a yield automaton included.
- **Spans are the next section.** "This subtree sits at words `i..j`" is not a condition on the yield;
  it is the span form.

### The span form: parsing by theorem

The same condition, "the yield is the sentence `w`", read at a second resolution. Instead of asking what a
subtree's yield does to the sentence automaton, ask where it takes it: a copy `(R, i, j)` of rule `R` stands
for "`R` spells words `i+1..j`", the token automaton's start and end positions for that subtree. At such a copy a
production keeps exactly the splits of `i..j` along its body: read the body left to right from `i`, a
token steps one word on, each reference starts where the reading stands and ends at its own `j`, and the
reading ends at `j`. These kept splits are the pair-label kept set of the token automaton; the copies that are
productive and reachable from `(s, 0, n)` are the CKY items, at most `(n+1)²` per rule. `span_form(pricing, w)`
builds that span grammar and prices it as every constrained grammar is priced: the rows carried to the copies,
conditioned on the span grammar's derivations, through the chart (CONSTRAIN's `Law()` route). Its law is the
posterior over the parses of `w`, and its derivations, forgotten, are exactly the parses: the same forest the
yield automaton builds, so the probability of the sentence, every parse's posterior mass and the surprisal
agree. A sentence the grammar cannot spell is refused, never priced as a zero law.

```python
from scfg.parse_by_theorem import k_best_parses, perplexity, recognised, surprisal
from scfg.structure import span_form

e = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"').price()
w = ["x", "+", "x", "*", "x"]
form = span_form(e, w)                     # a SpanForm: the span grammar, priced at the posterior over the parses of w
form.items                                 # the CKY items (R, i, j): "R spells words i+1..j"; six here
form.copies_per_rule()                     # {'E': 6}: at most (n+1)² copies per rule
form.acceptance()                          # P_m(w): the yield automaton's acceptance probability, again
form.log_acceptance()                      # ln P_m(w), for a sentence too long for a double
best = k_best_parses(e, w, 2)              # the parses of w, most probable first (the probability order; its tail checked against the floats with a 1e-13 margin)
[form.posterior(t) for t in best]          # [0.5, 0.5]: both parses use the same productions
surprisal(e, w)                            # -ln P_m(w)
perplexity(e, [w, ["x"]])                  # per sentence, not per token: exp of the mean surprisal of a sentence (omega=: data-provenance weights)
recognised(e, ["x", "+"])                  # False: the sentence has no span form
```

**Marked constituents.** A mark `(a, b)` brackets words `a+1..b` (a partly bracketed sentence): every copy
whose span crosses a mark (`i < a < j < b` or `a < i < b < j`) is dropped. The same pricing then gives the
posterior over the parses that respect the marks; no respecting parse is a refusal. A mark forbids what crosses it and
forces nothing: a parse with no node over exactly the marked words is kept.

```python
from scfg.parse_by_theorem import k_best_parses
from scfg.structure import span_form

e = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"').price()
w = ["x", "+", "x", "*", "x"]
marked = span_form(e, w, marks=[(0, 3)])   # "x + x" is a constituent: the item (E, 2, 5) is dropped
k_best_parses(e, w, 5, marks=[(0, 3)])     # the one parse that respects the mark
```

**Where a constituent sits.** `form.constituent_table()` maps each item `(R, i, j)` to the expected visits of
its copy at the span grammar's pricing: the expected number of `R`-nodes on words `i+1..j` under the posterior
(the field's inside-outside marginals, read off the pricing). It is the probability that an `R`-constituent
sits there whenever no parse puts two `R`-nodes on one span; a cycle through `R` whose other parts spell no
word can (`S -> S | "a"` at `a` counts `1/(1 - P(S -> S))` nodes on `(S, 0, 1)`), and then the table counts
the repeats.

```python
from scfg.structure import span_form

e = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"').price()
table = span_form(e, ["x", "+", "x", "*", "x"]).constituent_table()
table[("E", 0, 3)], table[("E", 2, 5)]     # 0.5 and 0.5: "x + x" or "x * x" is a constituent
```

**Prefixes.** A prefix `u` is viable when CONSTRAIN by its prefix automaton is not refused; the odds of the next
token `t` are the ratio of the acceptance masses of the prefixes `u t` and `u` (summed over the tokens, the
probability that the yield goes on past `u`); the completions of `u` are drawn exactly by the prefix
automaton's drawer.

```python
from scfg.parse_by_theorem import completions, next_token_odds, viable

e = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"').price()
viable(e, ["x", "+"])                      # True
next_token_odds(e, ["x"])                  # {'*': ..., '+': ...}: the chances the yield goes on with * or +
next_token_odds(e, ["x", "+"])             # {'x': 1.0}
completions(e, ["x", "*"]).draws(3, seed=1)   # derivations whose yield starts "x *", at the grammar's odds
```

**The program's own E-step.** For an observation a constraint automaton recognises (a sentence through its
span form or its yield automaton, a sentence with marks, any `Automaton` you bring), the expected uses of a
production under the law given the observation are the sum, over the production's copies in the constrained
grammar, of their expected uses at its pricing: visits times the row, one linear solve. `sentence_counts`
is that count function for a weighted set of sentences, so EM runs on strings with no inside-outside code
of its own, and it reads its fit, so `em` checks the fit never falls. `AutomatonCounts` is the count function for
any constraint automata (an observation tied to one grammar, a yield automaton, is given as a function of the
grammar, since a round may mask productions).

```python
from scfg.estimation import em
from scfg.parse_by_theorem import AutomatonCounts, constrained_counts, sentence_counts

e = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"').price()
w = ["x", "+", "x", "*", "x"]
count_fn = sentence_counts([w, ["x", "*", "x"], ["x"]], omega=[2, 1, 1])
count_fn(e)                                # the expected production uses given the sentences
run = em(e, count_fn, rounds=5)            # EM in shares on sentences; every round prices safely
count_fn = sentence_counts([w], marks=[[(0, 3)]])   # marked constituents feed the same E-step
```

- **Drawn or installed.** `span_form(...)` installs the conditional share vector on the span grammar, and
  `Drawer(pricing, yield_automaton)` draws the same posterior with nothing installed. The escort and the geometric
  mixture of a posterior are the moves of [Tune and estimate](#tune-and-estimate) applied to `span_form(...).priced`.
- The span form is built for a sentence automaton. A tree seen down to a frontier and the fibre of an
  annotation have no automaton here, so no count function is offered for them.

### Annealed and Viterbi EM, by TARGET

Annealed (deterministic-annealing) EM counts each sentence's parses at the posterior raised to a power `β`;
Viterbi (hard) EM counts only each sentence's best parse. Neither steers the program's own rounds: EM in shares
(`em`) is untouched. The program measures and hands the numbers back, and you choose what to do with them.

- `tempered_counts(pricing, sentences, beta, omega=None)`: for each sentence, the expected uses of every
  production under the escort at `β` of the posterior over its parses (the forest's pricing raised to `β` and
  re-read through the chart, then the counting bridge (the inside–outside identity) at that share vector), summed
  with the weights `ω`. The table conserves flow with root mass one, so TARGET takes it. At `β = 1` it is
  `sentence_counts`' table. A sentence may also be a constraint automaton (or a function of the grammar that
  returns one). A `β` at or below a forest's abscissa of convergence (its discovery exponent) is refused with
  that exponent named; a finite forest admits every `β > 0`.
- `tempered_fit(pricing, sentences, beta, omega=None)`: `(1/β) Σ_i ω_i ln Σ_parses P_m(τ)^β`, the annealing free
  energy, read off each forest's powered sum (no parse is listed). At `β = 1` it is the ordinary log fit.
- `best_parses(pricing, sentences)`: each sentence's most probable parse (`k_best_parses(..., 1)`), handed back
  as derivations. `best_parse_counts(pricing, sentences, omega=None)`: their `ω`-weighted uses, a count table of
  root mass one that TARGET takes. TARGET at it installs the same share vector the plug-in (`estimate`) gives the
  corpus of the best parses. `best_parse_fit(pricing, sentences, omega=None)`: `Σ_i ω_i ln max_parses P_m(τ)`.

Both iterations go back in by the share map, TARGET at measured counts:

```python
from scfg.parse_by_theorem import best_parse_counts, best_parse_fit, tempered_counts, tempered_fit
from scfg.target import from_expected_counts

m = scfg.Grammar.from_text('S -> S S | "a" | "b" | T\nT -> "a" "a"').price()
corpus = [["a", "a", "b"], ["a", "a", "a"], ["b", "a"]]
annealed = viterbi = m
for _ in range(5):          # annealed EM at beta = 2: TARGET at the tempered counts
    annealed = from_expected_counts(annealed.grammar, tempered_counts(annealed, corpus, 2.0))
for _ in range(5):          # Viterbi EM: TARGET at the best-parse counts
    viterbi = from_expected_counts(viterbi.grammar, best_parse_counts(viterbi, corpus))
tempered_fit(annealed, corpus, 2.0) >= tempered_fit(m, corpus, 2.0)        # True: the annealed round never lowers it
best_parse_fit(viterbi, corpus) >= best_parse_fit(m, corpus)               # True: the Viterbi round never lowers it
```

Each such round installs a subcritical grammar (TARGET's own guarantee), and each never
lowers its own objective: the annealed round never lowers the tempered fit at its `β`, the Viterbi round never
lowers the best-parse fit. At `β ≠ 1` the annealed round can lower the ordinary fit. Drawing
parses from the forest's escort and fitting the draws is a different algorithm, supported and not wrapped:
`Drawer(scfg.escort(span_form(m, w).priced, beta))` draws them.
### Strings: what the yield keeps of a derivation

`parse_by_theorem.parse_surprisal`, `parse_entropy` and `chain_rule` split a derivation's surprisal into its word's
and its parse's; `parse_count` counts the parses of a word (infinite exactly when its parse forest is cyclic;
`structure.yield_neutral_cycles` finds the cycles that pump nothing). `measure.string_entropy` and `string_divergence`
estimate the entropy and the divergence of the string law (Monte Carlo with a half-width, beside a certified
enumerated bracket); they parse every word they draw, so one long word can take most of the time ([the times by
length](SCALE.md#sentences)); `max_length=` refuses the measurement before that; `posteriors_agree`, `ambiguous_upto` and `same_string_law` are bounded checks (ambiguity is
undecidable in general). A difference between two laws is reported only when it is certified; where the floats cannot
tell two laws apart, near the critical wall, the comparison raises `Undecided`.

## Bring your own charge family

A family (a `scfg.ChargeFamily`) implements one of two interfaces:

- `scfg.DataCharge`, with one method `of(content) -> float`. It sees a production's `tokens`, `cost`, `label` and
  `ref_count` (number of references), a `scfg.ProductionContent`, and no rule names, so renaming or merging rules
  cannot change it.
- `scfg.ComponentCharge`, with `of_component(grammar, component, below)`: a charge that reads the
  pricing of the rules a component reaches outside itself.

```python
class TokenLength(scfg.DataCharge):
    def of(self, content):
        return 1.0 + sum(len(t) for t in content.tokens)

isinstance(TokenLength(), scfg.ChargeFamily)   # True: so it goes wherever a charge goes
scfg.check_family(TokenLength(), [g]).ok   # True: positive, local, unchanged by renaming and splitting
g.price(charge=TokenLength())
```

`check_family` checks the contract a family proves at registration: the positivity condition (positive on every
production), LOCALITY (a new start above the grammar and an unrelated sibling component leave every
original production's charge unchanged), and naming and merge invariance. A `ComponentCharge`
receives the whole grammar, so locality is checked, not assumed.

**A charge that reads the pricing below** is a `scfg.ComponentCharge`: `below` holds the charge, the shares and the solved
charges of the rules a component reaches outside itself, as arrays over the whole grammar.

```python
class PayBelow(scfg.ComponentCharge):
    """A production is charged one, and as much again as the solved charge of every rule it calls below its component."""
    def of_component(self, grammar, component, below):       # one charge per production of the component's rules
        rows = [q for q in grammar.productions if grammar.rule_index(q.rule) in component]
        return [1.0 + sum(below.solved_charge[k] for k in map(grammar.rule_index, q.refs) if k in below.rules)
                for q in rows]

two = scfg.Grammar.from_text('S -> S T | "a"\nT -> "t1" | "t2" T')
two.price(charge=PayBelow()).charge[("S", 0)]          # 2.4142: one, and Γ̄(T) = √2
scfg.check_family(PayBelow(), [two]).ok                # True
```

The one the package ships is the Diversity charge, `scfg.DiversityCharge()`, in `scfg.families`:

```python
dv = scfg.Grammar.from_text('''
    S -> S T | "a"
    T -> "t1" | "t2"
''').price(charge=scfg.DiversityCharge())
dv.charge[("S", 0)]                    # 0.5: S -> S T commits to T, which has two equally likely derivations
dv.cut                                 # True: priced on the cut skeleton, drawn on the full grammar
dv.with_shares({"S": [1.5, 0.5]})      # the charge stays frozen; only the shares move
dv.mask(("T", 1)).priced.charge[("S", 0)]   # 1.0: a structure change solves a new base
scfg.cut.rechart(dv).expected_charge   # {'S': 1.84233, 'T': 1}: on the full grammar
```

A production is charged `1 / Π eff(S)` over the rules `S` it references outside its own component, `eff(S)` the
diversity (`exp` of the entropy) of the law from `S`. The charge is solved once, bottom-up, at the family's frozen
share vector (equal shares for the Diversity family; a `ComponentCharge` may name another with `frozen_shares`), and
frozen: every share move acts at that charge, and a structure change solves a new one.
`scfg.families.certified_exports(g)` encloses the exports, the charge and the base in certified intervals
(`certified_exports(g, tolerance)` reaches a tolerance by tightening iterations of each component's solve,
`tightening_iterations(g, k)`; `scfg.families.ledger(g, pool, shares)` reads the entropy ledger at any export vector
term by term); the certificate of a Diversity pricing reads them (`charge_certified == "band"`). They are certified,
not tight: their widths, in `ln eff`, are below `1e-10` on small grammars, about `4e-4` on C and `6e-7` on Java; they
are vacuous at the top of Python, `Undecided` on PL/SQL. The solved charge `Γ̄(R)` is then the expected charge of the
*piece* of a derivation inside `R`'s component. Estimation reads such a pricing by its cut (IV.20(d), the cut arm):
the counts and the flow on the full grammar, the count system on the cut — the plug-in reproduces the count ratios,
the pooled estimator pools charge over pieces, the prior adds the cut law's expected uses — and EM, the certified
decision (an imported environment enters at the frozen charge), expected-count targets, count conditions and
solved-charge targets likewise (a target there names the solved charges `Γ̄^cut` (the piece's expected charges), and
its member closest to a base, `member(base)`, is a cut pricing too); an estimate with zeros keeps the frozen charge on
its support. Refused there with the reason: the readings that need a data charge (`max_entropy`, a cross-reading's
second charge, the graded counting sequence, `flat.flat_law`). `Expect.total_charge()` at a cut pricing is the frozen
charge accumulated over the whole derivation (the re-chart's `Γ̄′(s)`), not `Γ̄^cut(s)`.

```python
corpus = dv.sample(200, seed=1)
scfg.estimate(dv, corpus).priced.cut   # True: the count ratios, read through the cut's chart
scfg.estimate(dv, corpus, scfg.Pooled())   # charge pooled over pieces, not whole subtrees
scfg.DiversityBase().build(dv.grammar) # the Diversity base as a recipe: re-solved after a change
scfg.families.certified_exports(dv.grammar).log_hi["T"]        # 0.6931: at most this, ln 2; .log_lo the lower end
```

## Countable grammars

`scfg.countable` reads a grammar with countably many rules from a FINITE DESCRIPTION: a start rule and a function
giving the productions of any rule, `scfg.CountableGrammar` (a charge and shares) or `scfg.CountableLaw` (a law that
is read, never installed). A chain (`CountableGrammar.chain`) and a one-counter pattern (`.one_counter`) are built in.
A rule may have infinitely many productions, so its shares are measured against one, not against their number: a
*share profile* gives each rule positive shares that sum to one, and for positive shares without that condition (the
*unnormalised* ones) their sum at a rule is its *share scale* (IX.D3).
Every computation reads finitely many rules, and every result says which clause it rests on and which of the
clause's hypotheses were checked on the rows read and which are the caller's promise; productivity of a countable
skeleton is never reported as checked, and a promise that the rows read show false is refused.

```python
from fractions import Fraction as F
from scfg import countable

# R_n -> a | <R_{n+1}>, shares 1/2, a charged 1, the pass of R_n charged 4^-n: no charge floor
w3 = countable.CountableGrammar.chain(lambda n: [(0, 1, F(1, 2)), (1, F(1, 4**n), F(1, 2))])
e = countable.solved_charge_ends(w3, 0, 60)
e.lower, e.upper, e.is_bracket     # 1.24195..., 1.35990..., False: the least end and the greatest end (IX.98(b))
```

Without a charge floor the iterates from zero and from infinity can close on two different solved charges, so the
pair is called a bracket only under a charge floor at unnormalised shares of share scale at most one (IX.12(a),
IX.11(b), IX.98(a)), on every countable skeleton, productive or not (above share scale one the two limits differ under
a floor, IX.11(b) on IX.W38(ii)); `e.claims` lists what the call's hypotheses carry. A rate is reported only
where it is proved (IX.12(c′)); on a chain that closes at order `1/n` none is (IX.12(c)).

**A rule with infinitely many productions** is given as a `countable.InfiniteRow`, with what the description knows of
its tail, as the caller states it: its share scale or its tail sums (the tail share is then exact as stated; the two
must agree when both are given) or a bound on its share scale (an upper bound as stated: the lower ends are then
sound, and neither their convergence nor a joint bracket is claimed), and a lower bound on the tail's charges
(`tail_charge_bound`). What the caller states is entered in the result's `hypotheses` as a promise; at an
`InfiniteRow` the module reads only the kept productions (a finite row is read whole). `rule_cut_ends` keeps finitely
many productions of every rule. The lower end prices the dropped tail as one terminal production at a charge `tsc` at
most every dropped charge; the cut keeps the kept shares as they are (IX.145(a), IX.12(d)). A hypothesis of a clause
that ranges over every rule (the tail stop's charge at most every charge, a charge floor, a share scale) is checked
only where the check covers every rule, as on a one-counter pattern; otherwise it is the caller's promise
(`promised=`, the grammar's declared floor and scale), and the claim that needs it is worded "under the caller's
promise that …" or not issued; a row read later that contradicts a promise records it and withdraws the claim. The
convergence of an end along the kept sets is never claimed from the rows read at one `N` alone. The renormalised cut
divides the kept shares by their share scale, and it is offered only where IX.145 states something of it. With an
indexing and a level `n` the two systems of the joint bracket hold the later rules at `tsc` and at infinity
(IX.145(e)). `cut_rows` brackets the output row (IX.145(f)), and `tail_error_bounds` evaluates the error in the tail's
share in exact rationals before any solve (IX.145(g)).

```python
def row(n):   # R_n -> <R_{n+1}> (share 1/2) | t_1 | t_2 | ... (shares 2^-(k+1)), every charge 1
    return countable.InfiniteRow(lambda k: (1, 1, F(1, 2)) if k == 0 else (0, 1, F(1, 2 ** (k + 1))),
                                 share_scale=1, tail_charge_bound=lambda k: 1)

g = countable.CountableGrammar.chain(row, charge_floor=1, share_scale="one")
b = countable.rule_cut_ends(g, 0, 30, tsc=1, n=30)
b.is_bracket, b.lower, b.upper    # True, 1.41421..., 1.41421...: the joint bracket around sqrt(2) (IX.145(e)(iv))
```

**A law on countably many rules** is read, never installed: its rows are probabilities, and `finishing_lower` and
`expected_charge_lower` bound its finishing probability and its expected charge from below, by the derivations within
a depth. The result's `proper` says whether every row read sums to one (they are read as they stand); a cost may be zero
here, as nothing is priced.

```python
half = F(1, 2)
walk = scfg.CountableLaw.chain(lambda n: [(0, half), (1, half)])     # R_n stops with probability 1/2, else calls R_{n+1}
countable.finishing_lower(walk, 0, 60).lower                         # 1 - 2^-60, up to rounding down
countable.expected_charge_lower(walk, 0, 60).lower                   # just below 2, the expected number of nodes
```

The module also offers the two rule truncations of IX.145(d), a read law's finishing probability and expected charge
from below (IX.110(a), IX.109(a)), the fold onto finitely many classes (IX.81, IX.113), the linear one-counter test
(IX.118: whether a linear one-counter law finishes, and whether its expected size is finite, decided in exact
arithmetic from its finitely many rows, nothing promised), the local rate from below (IX.42(a), IX.69(a)), and the
refusal of equal shares at a rule with infinitely many productions (IX.111).

## Recursive programs

`scfg.RecursiveChain` holds a recursive program at finitely many vertices (IX.D37): routines whose vertices are
ordinary (a row of probabilities over the vertices of the routine, read and never installed), outlets of their
routine, or calls (an inlet of some routine and, for each outlet of that routine, the vertex where the run goes on).
Its skeletons are grammars of the package: the vertex skeleton (IX.D38), the skeleton at every outlet (IX.D49) and
the outcome skeleton (IX.D39), each refused with the rule that has no finite derivation where it is not productive.
`price` prices a share profile and a charge on one of them; the program's own rows are read by `returning`,
`reward`, `conditioned_on_returning`, `outcome_probabilities` and `conditioned_on_outlet`.

```python
from fractions import Fraction as F
from scfg.recursive import OUTLET, Call, RecursiveChain

def self_call(pc):   # IX.W73: e calls itself twice with probability pc, else returns by x
    return RecursiveChain({"A": {"e": {"c1": pc, "x": 1 - pc}, "c1": Call("e", {"x": "c2"}),
                                 "c2": Call("e", {"x": "x"}), "x": OUTLET}})

prog = self_call(F(2, 3))
print(prog.vertex_skeleton().to_text())      # e -> c1 | x, c1 -> e c2, c2 -> e x, x -> ε
priced = prog.price()                        # equal shares, charge one; the rows enter only through their steps
priced.solved_charge["e"], priced.rows["e"]  # 3.37228..., {'c1': 0.15693..., 'x': 0.84307...}
r = prog.returning("e")
r.probability, r.returns_with_probability_one, r.phase     # 0.5, False, 'supercritical' (IX.127(a), (b))
prog.conditioned_on_returning("e")["e"]      # {'c1': 0.333..., 'x': 0.666...}: the rows at pc = 1/3 (IX.127(d))
self_call(F(1, 3)).reward("e").value         # ≈ 8 (exactly 8): the expected visits of a run that returns (IX.127(c))
```

The pricing output is a new program (`priced.chain()`): the rows of the program are never changed. On the default
skeleton (the vertex skeleton where every routine has at most one outlet, the skeleton at every outlet otherwise)
the priced program returns from every vertex, its expected visits at most `Γ̄_sp(v)/γ_min` (IX.143(a), (b)); on
the vertex skeleton with several outlets only the tree law is claimed finite (IX.141). `returning` evaluates
IX.127(b)'s criterion on the rows through `phases.phase`, in exact arithmetic where the floats do not place the spectral
radius: at the edge (`pc = 1/2`, where it is one) the run returns with probability one and `reward` is infinite. Where a
verdict is not settled all the same, `returns_with_probability_one` is None and `reason` says "within the floats' tolerance
of the edge: not settled"; `reward` gives no value where the solve has no digits. Closer to
the edge than the outcome table's tree total can be placed (on IX.W73 within about `1e-7`), `outcome_probabilities` and
`conditioned_on_outlet` raise `Undecided` and claim nothing.

Where a routine has two outlets, the default skeleton is the skeleton at every outlet: a call references the
continuation at every outlet its callee can return by. On the vertex skeleton, which takes one outlet, a priced
program need not return (IX.143(e): on IX.W95 from `a` with probability `37/163`). `returning` answers there too, by IX.273's
criterion checked in fractions; the readings of one outlet (`reward`, `conditioned_on_returning`) are
refused; `outcome_probabilities` gives, for every vertex, the probability of returning by each outlet and
of never returning (IX.128(a)), and `conditioned_on_outlet` the program conditioned to return by an outlet with its expected visits (IX.128(b),
(d)). `profile_of` reads, through the chart, the profile that prices the program's own rows, and refuses where none does
(`Refused`, the law certified not of finite expected charge: IX.23(c) on the vertex skeleton, IX.143(c) on the
skeleton at every outlet, where a program can return with probability one at finite expected visits and be priced by
no profile, IX.143(f), IX.W96: that skeleton goes on at every outlet of a call where a run goes on at one, so the
expected charge on it can be infinite); where the floats cannot place the law it raises `Undecided`, "within rounding of the
edge: not placed", and claims nothing of whether a profile exists.

```python
two = RecursiveChain({"A": {"e": {"c": F(2, 3), "x1": F(1, 6), "x2": F(1, 6)},   # IX.W74
                            "c": Call("e", {"x1": "c2", "x2": "x1"}),
                            "c2": Call("e", {"x1": "x1", "x2": "x2"}), "x1": OUTLET, "x2": OUTLET}})
dict(two.outcome_probabilities().table["e"])  # ≈ {'x1': 1/2, 'x2': 1/4, 'nr': 1/4}
two.conditioned_on_outlet("e", "x1").expected  # ≈ 26: the expected visits of a run that returns by x1 (IX.128(d))
```

A program on countably many vertices is read through `scfg.countable` on its vertex skeleton.

## Types you will hold

| type | you get it from | what it is |
|---|---|---|
| `Grammar` | `Grammar.from_text`, `.load`, `.from_dict` | the skeleton: `rules`, `rule(name)`, `productions`, `start`, `pruned`; `.price()` |
| `PricedGrammar` | `g.price()`, `import_probabilities`, every move | a pricing: `charge`, `shares`, `solved_charge`, `probabilities`; print it; sample, measure, change |
| `Production` | `p.productions`, `g.rule(name)` | `key` = `(rule, i)`, `body`, `cost`, `label`, `text` |
| `Estimate` | `scfg.estimate`, EM | `.priced`, `.masked`, `.pruned`, `.change` (always a `Change` from the base) |
| `NamedArray`, `ProductionMap` | `p.solved_charge`, `p.probabilities`, `p.visits()` | read-only maps by rule name / `(rule, i)`, with `.array` |
| `Change` | `p.mask(...)` and every structure change | `.priced`, `.undo()`, `.record`, `.correspondence`, `.pruned` |
| `Estimate` | `scfg.estimate`, EM | `.priced`, `.masked`, `.pruned`, `.change` |
| `ClosestLaw` | `count_conditions`, `p.with_expected_size` | `.priced`, `.multipliers`, `.divergence`, `.duality_gap()`; prints a summary |
| `DualityGap` | `ClosestLaw.duality_gap()`, `scfg.duality_gap(answer, base, conditions, multipliers)` | any share vector checked at given multipliers: `.gap`, `.gap_bound` (certified), `.dual_value`, `.slackness`, `.meets` |
| `Sweep`, `Stage` | `scfg.Sweep(g, budget)`, `sweep.stage(count)` | the draws; what happens at a count |
| `Certificate` | `p.certificate()` | the solve's certificates |
| `ImportReport` | `p.imported` | what IMPORT masked and pruned, its residual |
| `RecastReport` | `g.recast(table)`, beside the rows | what RECAST changed: `x`, `radius`, the expected sizes, `change`, `move_to_target()` |

```python
import scfg

d = p.sample(seed=5)
fit = scfg.estimate(g, p.sample(50, seed=1))
ans = p.with_expected_size(15)
table = {"expr": [0.4, 0.6], "term": [0.5, 0.5], "factor": [0.5, 0.4, 0.1]}
rows, report = g.recast(table)
imported = g.import_probabilities(rows)
[isinstance(x, t) for x, t in [
    (p, scfg.PricedGrammar), (p.solved_charge, scfg.NamedArray), (p.probabilities, scfg.ProductionMap),
    (p.certificate(), scfg.Certificate), (d, scfg.Derivation), (fit, scfg.Estimate), (ans, scfg.ClosestLaw),
    (ans.duality_gap(), scfg.DualityGap), (report, scfg.RecastReport), (imported.imported, scfg.ImportReport)]]   # all True
```

Every record that carries a pricing calls it `.priced`, and every function that takes a pricing
takes such a record too.

## Keywords

| keyword | always means |
|---|---|
| `charge=` | a family (`StepCharge()`, `UnitCharge()`, `DiversityCharge()`, yours) or a fixed positive charge (array, `{(rule, i): value}`); None is the step charge, or the pricing's own |
| `shares=` | on a pricing: a share vector (`{rule: [m…]}`, `{(rule, i): m}`, array). On a change: a policy `Keep()` (default), `Law()`, `Equal()`, or a share vector on the new skeleton |
| `seed=` | an int (the same draws every time) or a `numpy.random.Generator` (used as is); None: fresh entropy |
| `start=` | a rule name: where a measurement or a draw (`rule=`) starts; default the grammar's start |
| `first=`, `count=` | a position in an order and how many (`scfg.enumerate`) |
| `budget=` | the sweep's repeat budget `δ`: the most expected fraction of repeats over the run |
| `mixture=` | the weights of an average of laws, named; only shares are installed |
| `new_charge=` | under a fixed charge, the values of the productions a change adds (also in `exact_depth_limit`, `ramped`, `eliminate_units`, `undo`) |

## Errors

Every error the package raises on purpose derives from `scfg.ScfgError`, and says what failed and where. An argument of the
wrong kind may also end in Python's own `TypeError`. A label in a message, such as (VII.29), names the statement of the book
behind it, for looking up; the sentence says what to do without it.

| error | when | also a |
|---|---|---|
| `GrammarError` | an undefined reference, a negative cost, a malformed file, bad shares or charge | `ValueError` |
| `NotProductive` | a reachable rule with no finite derivation (`.rules` names them) | `GrammarError` |
| `UnknownName` | a rule name or `(rule, i)` the grammar does not have; lists those it has | `KeyError` |
| `InvalidArgument` | a bad value: a negative count, an unknown mode | `ValueError` |
| `WrongType` | an argument of the wrong kind; says what to pass (`union(p, q, mixture=[...])`, `g.price()`) | `TypeError` |
| `OutOfRange` | a position past the end: a rank, an index, a size beyond the tables | `IndexError` |
| `Refused` | the program declines: a critical or supercritical law at IMPORT, a change whose result fails the gate, a size past the memory limit | |
| `Undecided` | a finite/infinite verdict the floats cannot certify either way (within rounding of a radius or abscissa of convergence, or of critical); carries `.certificate` | `Refused` |
| `Unrepresentable` | an object a proved statement says exists lies beyond what the doubles certify (the flat base's `x_U` on C and Java); carries `.target`, `.reached`, `.parameter`, `.refused_at` | `Refused` |
| `NotFormed` | a drawer is asked for a written-out skeleton it never makes (`Drawer.oracle()` of Laps or of the reach label) | `Refused`, `NotImplementedError` |
| `RefusedConditions` | no law on derivations meets the count conditions; carries its proof, `.chain` | `Refused` |
| `SolveFailed` | the solver could not verify `Γ̄`, the floats could not certify the pricing's radius below one at shares too near a face of the simplex, or a search settled on no value it can verify | |

```python
def raised(act):
    try:
        act()
    except scfg.ScfgError as err:         # every error the package raises on purpose
        return type(err)

finite = scfg.Grammar.from_text('S -> "a" | "b"')
finite_or_not = scfg.Grammar.from_text('S -> S S | "a"')
assert raised(lambda: scfg.Grammar.from_text('S -> A "b"')) is scfg.GrammarError        # A is not defined
assert raised(lambda: p.probability("factr", 0)) is scfg.UnknownName                    # the message lists the names there are
assert raised(lambda: p.sample(-1, seed=1)) is scfg.InvalidArgument
assert raised(lambda: scfg.union(g, p)) is scfg.WrongType                               # g has no price yet: g.price()
assert raised(lambda: scfg.Canonical(finite).at(2)) is scfg.OutOfRange                  # it has two derivations, 0 and 1
assert raised(lambda: p.escort(0.3)) is scfg.Refused                                    # that power of p has no finite sum
assert raised(lambda: scfg.dial.read_off_at_scale(finite_or_not, [0.6, 0.4], 1.2)) is scfg.Undecided   # radius 1.2, scale 1.2
assert raised(lambda: scfg.Drawer(p).reach("factor", 3).oracle()) is scfg.NotFormed     # its draws and densities need none
nearly = {"S": [2 - 1e-15, 1e-15]}                                                      # safe, but too near the edge for doubles
assert raised(lambda: finite_or_not.price(shares=nearly)) is scfg.SolveFailed
impossible = [scfg.Expect.total_size() <= 2]                                            # the shortest derivation has 3 nodes
try:
    scfg.count_conditions(p, impossible)
except scfg.RefusedConditions as err:     # the proof, checked again
    assert all(c.verify() for c in err.chain)
```

A missing file raises Python's own `FileNotFoundError`. `StallWarning` (a `UserWarning`) is a warning,
not an error: the flat base's stall guard fired (the floor over `L_c` above the fitted threshold).
`warnings.simplefilter("error", scfg.StallWarning)` turns it into one, which stops a long run before it starts:

```python
import warnings

with warnings.catch_warnings():
    warnings.simplefilter("error", scfg.StallWarning)
    base = scfg.FlatBase().build(g)       # no stall is predicted on this grammar: it builds
```

## Where this comes from

The book states, the Lean 4 library `priced-grammars` proves, the package computes. The book is published whole, as one PDF
and as one web page, the *complete edition*, in which each printed statement links to its Lean. They fit together as follows.

- **The book's labels.** The code cites the keys of the book's registry: I.10, II.D7, V.39(a) (a Roman numeral for the
  subject, which is not a chapter number of the book; the result's number, with `D` for a definition and `M` for a
  supporting theorem; clause letters). A primed key (V.24′, V.39(a)′) is a statement of its own; a part of a statement
  that the book prints under its own number (a clause, an item or a group of proof facts) has a row of its own,
  `I.10-P1`. The book numbers its chapters 1–21 across its five volumes and its results inside each chapter (Theorem
  4.13). `docs/BOOK_LABELS.tsv` gives, for each key, the number and the volume the book prints it under (the `printed`
  and `volume` columns), its kind, whether the book prints it, its title and its Lean names. Every module and test
  cites the keys of the statements it implements, and `tests/test_book_labels.py` checks that every key cited here is
  one of them. To find the code behind a printed number, look up its key in `docs/BOOK_LABELS.tsv`, then `grep -rn
  '<key>' scfg/`; each module's `## Implements` lists its keys.
- **The Lean theorems.** A full name such as `PricedGrammars.Book.ChapterI.exists_isNonnegFixedPoint_iff_and_unique`
  is a theorem of the library's statement layer `Book/`, one per result of the book, each proved from the library; a
  name such as `PricedGrammars.Skeleton.Productive` is a library declaration the module rests on. With the library
  beside this folder (`../lean`, as in the repository) or named by `PRICED_GRAMMARS=/path/to/the/library`,
  `tests/test_lean_citations.py` checks that every cited name is one of its declarations (`corpus/tree_index.txt` and
  `Book/`); without it those tests skip.
- **The guarantees.** `docs/GUARANTEES.md` lists the guarantees, `G1` onward, that the operations keep, each with the
  book's statements it rests on. Each `tests/guarantees/test_gNN_*.py` opens by quoting the guarantee it checks, word for
  word, and a test compares the quotations with that file.
- **The witnesses.** `tests/witnesses/W_<label>.py` are the book's witness grammars, the grammars that
  show a claim fails without one of its hypotheses, with the exact values the Lean witnesses state.
- **What floats keep of proofs.** The theorems are exact; the package computes in IEEE doubles. Where a result is a
  certificate (a bracket, a bound, a refusal) the package checks it under outward rounding, or in exact arithmetic
  (the refusals of count conditions), and the docstring says so; where it is an identity the tests check it to a
  stated tolerance; a reading the Lean does not give is not claimed, and the docstrings say "checked", "bounded" or
  "read from the grid" where that is what happens.

The map of the code is `ARCHITECTURE.md`. Each module's docstring names the book's statements and the guarantees it
implements; the next section gives them by section of this file.

## The statements behind each section

The keys of the book's registry and the guarantees, for looking up in `docs/BOOK_LABELS.tsv` and `docs/GUARANTEES.md`.

**Load a grammar.** I.D1, I.2 (the gate). Guarantees: G1.

**Price it.** I.D4, I.8; I.11 and II.34(c) (the checked bracket and its row bounds), II.44(a); I.32, I.36
(monotonicity in a production's charge, self-compensation; I.32(e): cheapening a derivation's productions by one
common factor); I.39 (a share transfer, `share_transfer`; witness W-I.39); III.16(d) (pricing out is not masking);
III.18(d) (a supplied charge's band, `charge_certified`); III.19(e), III.19(e)′ (`scfg.solve_calculus.share_step`);
the further readings: I.D10, I.15(b) (`implied_charge`), I.D17, I.17 (mean shapes, rungs; I.17(h): where a rung's
fixed point exists), I.D15, I.19, III.D11, III.15 (`selection_bound`, `ceiling_bound`, the depth-lowering
`witness_share`), I.25(a), I.40 (`generation_counts`); the solver's calculus: III.D5, III.4, III.D8, III.6, III.D10,
III.13, III.14, III.20. Guarantees: G1, G2, G4–G7, G10, G11, G24, G36, G85, G99.

**Read a law of your own.** I.31, I.38, II.58 (RECAST and IMPORT); I.42, I.45, I.47, I.49–I.55 (the phases);
I.D22–I.D25, I.43, I.44 (the dial). Guarantees: G8, G51, G61, G105.

**Draw derivations.** Chapter 9 (II.D24, II.48, II.49; II.49(b): the stop test of the probability order); conditioned
draws: VII.D27, VII.48 (the reach label, the windows with VII.47's cost, the quota law and the quota draw); VII.D28,
VII.49 (coverage), VII.50 (the regular mixture), VII.51 (the density reading and the importance estimate); the
finite-machine weightings: VII.D31, VII.52(c), (d), VII.56. Guarantees: G69, G95, G102.

**Sweep.** Chapter 12 (V.D11, V.D13 (the repeat measure fixed with the run), V.D15, V.D16, V.22 (the two-component
witness), V.24(b), (e), (f), (g) (the frontier and expected size `O(ln N)`, the size `Θ(ln N)`; the flat base),
V.24(k) (the gap criterion, `order_one_gap`), V.24(h) (the heavy mass, `SizeTables.heavy_mass`), V.24(l) (the stall
guard and `Stage.size_floor`, about the exact sweep's stage law, carried to the run's by the book's argument),
V.27(e), V.30, V.31(c) (the occupancy bound), V.36′ (the measure decides the cost at the tie; the exact measure read
block by block, `BlockTables`)), I.D18, I.29 (I.29(d): the flat base exists at every productive grammar), I.30(b)
(`x_U` strictly below the singular point; its refusal where the doubles cannot reach it is a limit of the package),
IV.D5, IV.17 (the bases); the truncation certificate of V.D16 and V.29(c) (the cap `e^{λΛ}`, `κ_𝒥` read one-sidedly,
the size bound `κ°_𝒥`); the stage law drawn top-down, its counter skeleton never built; the unit base the ramp sweep's
default for a bare grammar (Laps prices a bare grammar at the Diversity charge by default); every verdict resting on a
certificate checked under outward rounding; V.D19, V.36 (`Sweep.classes`, block staleness). Guarantees: G24, G25, G54,
G63–G68, G79.

**Laps.** V.D20–V.D26 and II.D22 (the forced law with exit rules and forced stays, the pair skeleton, the cumulative
head refreshed at every stop test, the search steered by the collision reading and certified by the head-exact
reading, the pace rule and the hold); V.37 (the forced law), V.38 (the head-exact measure a repeat measure), V.39
(what a forced stay does), V.40 (attainability), V.41 (the certificate, the hold, the cost mode), V.42 (the acyclic
grammar at Diversity), V.43, V.43‴ (G25 at Laps, at checkpoints whose stages met the budget; V.43″, the pass-loop
witness W-V.43′), V.44 (statelessness); II.45 (the cross collision system, G14); every verdict resting on a
certificate checked under outward rounding; Laps on the caller's law with no size read, pricing a bare grammar at the
Diversity charge by default; the forced law in place of any stay-share move, the collision reading and the head-exact
reading in fixed roles (the one steers, the other certifies). Guarantees: G90–G92, G25 at Laps.

**Enumeration Sweep.** II.48, II.49 (the canonical and the probability order). Guarantees: G69.

**Measure.** Chapters 4 and 9 (II.2–II.37; II.29(d): `equipartition_interval`; II.36(c): inference on a law's support;
II.45: the cross collision); II.44 (the enclosures; at a Diversity pricing read at the certified band, III.18(d),
IV.21); the further measurements: II.51, II.52 (the spine), II.7, II.8(e), II.14 (cumulants of every order, the row
family), II.D12, II.D23, II.17–II.20, II.22, II.26(b), II.46, V.15 (counting sequence and discovery per component),
II.54 (forgotten images), III.22(c) (`pressure_bounds`), II.37(f) (`max_entropy_at_radius`), II.41(b), (c), II.42,
II.43(a) (`law_visits`), II.50 (coverage). Guarantees: G3, G12–G16, G61, G62, G70, G71, G73, G74, G81, G100, G103.

**The stage certificate.** V.19 (a), (a′)(i)–(iv), (b); II.D11 (the widening grid), II.24 (the recursion), II.34 (the
interval form). Guarantees: G24.

**Tune and estimate.** The size tilt: I.37(a), (c), (d), II.38(e) (the escort's certificate), II.39(e) (the geometric
mixture outside `[0, 1]`; with a mask's pricing first, II.D21), VI.26(b) (the shrink margin toward a base, at
III.D11's witness share), VI.36 with I.24(c) (a face that passes the gate with an orphan that is not productive is a
wall, not a limit), II.53 (the natural domain, `scfg.domain`), Chapters 10 and 11 (VI.9(d)′: EM's convergence; VI.33,
VI.34: the MAP round and the generalised round, the partial round's sign check I.20; VI.D18, VI.35: split–merge
training in shares (refinements, fibre observations, the refined shares, the merge back, the spread, share mixtures of
the copies); VI.12: the share enclosure of a decision; its cut arm: IV.20(d)); more estimation: VI.D6, VI.6–VI.8,
VI.9(e)(iii); second-order tuning and emphasis coordinates: VI.15(a), VI.17(c), VI.19(b), VI.20–VI.23, VI.26(c),
VI.27, VI.28, III.23. Guarantees: G38–G47, G52, G53, G83, G86, G87, G89, G97, G101.

**Targets.** VI.41 (`linear_objective`), VI.24 (with (e), `from_frequencies`, and (f), the cut arm), VI.29, VI.31
(with (f)'s cut arm; (d), (j): the refusal, whose certificate is verified in exact arithmetic). Guarantees: G50, G82,
G88.

**Change structure.** Chapters 7, 8 and 13 (VII.D2–VII.D25, VII.3(d) (`annotation_measure`), VII.24, VII.29,
VII.30(a), (b), (e) (`lift_divergence_bounds`), VII.34(b) (a product's charge), VII.39, VII.40, VII.40′
(`selection_radius`: the selection bound `ρ_sel`), VII.28(d) (the union and composition cells: `summand_divergence`,
`context_law`, `context_divergence`), VII.41, VII.42′ (a composite's LAW), VII.44 (constraints compose), VII.D29 and
VII.53 (conditions on the words: the yield automaton; VI.D15, bodies and the ordered yield), VII.D30, VII.54, VII.55
(the span form: parsing by theorem, marked constituents, the constituent table, k-best, surprisal, prefixes, the
counting bridge as the E-step of VI.9; VII.54(f)′, VII.54(f)″: the tempered counts and the best parses handed back for
annealed and Viterbi rounds)); III.16(d) (a mask, not a re-charge); named laws: a law named by a property (the model
average, by its mixture) enters by the chart, only its shares installed; more of a change: VII.D2, VII.D16, VII.D23,
VII.7(e), VII.9, VII.25–VII.28, VII.29(c), (d), VII.32–VII.35, VII.38, VII.40(b), VII.42(d), VII.53; strings: VII.57.
Guarantees: G31–G33, G36, G37, G49, G57–G60, G72, G75–G78, G80, G84, G96, G98, G104.

**Bring your own charge family.** I.D4, I.8(b)–(d) (`check_family`: positivity condition, locality, naming, merge),
I.D14, II.D13, Chapter 6 (IV.4: `ledger`; IV.21: `certified_exports`, `tightening_iterations`); IV.21(d), IV.21(d)′.
Guarantees: G54.

**Countable grammars.** IX.12, IX.98 (the ends from below and from above), IX.42, IX.69, IX.81, IX.109–IX.111, IX.113,
IX.118, IX.145 (the rule cut and the rule truncations). Guarantees: G109, G117, G121, G126, G130, G132–G134.

**Recursive programs.** IX.D37–IX.D39, IX.D49, IX.23(c), IX.127, IX.128, IX.141, IX.143. Guarantees: G135.
