# scfg: stochastic context-free grammars, priced

`scfg` turns a context-free grammar into a stochastic grammar by **pricing**, not by choosing probabilities:

- a **charge** puts a positive number on every production (by default the step charge `1 + cost`);
- the **solved charges** `Γ̄` are solved from the charge and the shares: `Γ̄(R)` is the expected charge of a derivation
  from rule `R` under the pricing output;
- a **share vector** `m` says how each rule's solved charge is split among its productions (equal shares by default);
- the probabilities `P(p|R) = m_p · Γ̄(R) / (n_R · Γ̄(p))` are read off at the end, as **output** (`Γ̄(p)` is the solved
  charge through production `p`, `n_R` the number of productions of `R`).

`Γ̄` is the one nonnegative fixed point (I.10) of the book's operator (I.D7): `Γ̄(p) = γ(p) + Σ Γ̄` over the children `p`
calls, `γ` the charge, and `Γ̄(R) = n_R / Σ_p m_p/Γ̄(p)`, the `m`-weighted harmonic mean of its productions' `Γ̄(p)`; so
each row of `P` sums to one.

Every share vector at every positive charge prices to a proper, strictly positive, subcritical grammar: every derivation
finishes with probability one and the expected size is finite. No function installs a probability row. A table of your
own becomes a priced grammar only by a test (`import_probabilities`), which reads it through the *chart*, the map from a
law to the one share vector whose pricing reproduces it (I.D12).

With a priced grammar you can draw derivations, ever larger and more varied ones without tuning anything; measure
entropies, divergences, collisions and the pace of discovery; fit the shares to derivations or to sentences; ask for the
closest law that meets conditions, or a proof that none does; and change the grammar, with an undo.

The package is the reference implementation of the book *Stochastic Context-Free Grammars and the Harmonic Mean*. A label
such as I.10 or II.D7 names a statement of the book, and G1, G2, … the guarantees listed in `docs/GUARANTEES.md`; you can
use the package without either.

## Install

```
git clone https://github.com/reconditator/priced-grammars priced-grammars && cd priced-grammars/python    # Python 3.11 or later
python -m venv .venv && . .venv/bin/activate   # a virtual environment of its own (on Windows: .venv\Scripts\activate)
pip install -r requirements-lock.txt -e .      # the tested environment, pinned
```

**Install from the clone, not from PyPI.** This package is not on PyPI, and the project of the same name there is
unrelated: `pip install scfg` fetches somebody else's code.

`pip install -e .` alone takes looser bounds (`numpy`, `scipy` and `threadpoolctl` are all the package needs). The tests
and how long they take are in [`docs/TESTS.md`](docs/TESTS.md).

## One grammar, from the text to a target

Every Python block of this file runs in the test suite, and the values in the comments are held against the run.

**A grammar** is text (or JSON, or built in code). The first rule is the start; a quoted string is a token, a bare name a
rule.

<!-- setup -->
```python
import scfg

g = scfg.Grammar.from_text('''
    expr   -> expr "+" term | term
    term   -> term "*" factor | factor
    factor -> "x" | "1" | "(" expr ")"
''')
```

**A price.** Nothing has to be chosen: without arguments it is the step charge at equal shares.

```python
p = g.price()
print(p)
```

```text
start expr; spectral radius 0.61691
rule    solved charge  i  production       share   charge  through p  P
expr    6.21991        0  expr "+" term    1.0000  1       10.6181    0.2929
                       1  term             1.0000  1       4.39814    0.7071
term    3.39814        0  term "*" factor  1.0000  1       5.80099    0.2929
                       1  factor           1.0000  1       2.40285    0.7071
factor  1.40285        0  "x"              1.0000  1       1          0.4676
                       1  "1"              1.0000  1       1          0.4676
                       2  "(" expr ")"     1.0000  1       7.21991    0.0648
```

A production is addressed as `(rule, i)`, its row `i` in its rule: `("factor", 2)` is `factor -> "(" expr ")"`. The last
column is the output. To move the law, move the shares or the charge; the package solves again:

```python
p.probability("factor", 2)                                    # 0.0648
dearer = p.recharge({("factor", 2): 0.7})                     # parentheses cost e^0.7 times as much ...
dearer.probability("factor", 2)                               # 0.0571: ... and are drawn less
p.with_shares({"factor": [1.5, 1.2, 0.3]}).spectral_radius()  # below one, as at every pricing
```

**A draw.** `sample` draws from the priced law. A *sweep* starts from the bare grammar and draws ever larger, ever more
varied derivations, keeping the expected fraction of repeats under a budget:

```python
[d.text for d in p.sample(5, seed=1)]         # ['x', 'x', '1', 'x+x', 'x*x']

sweep = scfg.Sweep(g, budget=0.05)            # at most 5% repeats over the whole run
for count, d in sweep.draws(seed=1):          # endless: you stop it
    print(d.text)                             # x*x, x+1, 1, (x*x), (1*1), (x), x*1+1, 1*1*(x), ...
    if count == 8:
        break
```

**A measure.** Every number that has a formula is read from the pricing, not estimated from draws:

```python
p.expected_size()                             # 6.2199: production applications per derivation
p.entropy()                                   # 4.4125 nats
p.discovery_exponent()                        # 0.8786: distinct derivations among N draws grow like N^0.8786
scfg.measure.production_visits(p)[("factor", 2)]   # 0.1488: pairs of parentheses per expression, on average
scfg.measure.expected_size_bracket(p)         # (6.219910799162, 6.219910799167): two ends around the exact value
```

**A target.** Say what the derivations should do on average, and get the closest law that does it (least divergence from
`p`), or a certificate that no law can:

```python
one = scfg.count_conditions(p, [scfg.Expect(("factor", 2)) == 1])   # one pair of parentheses per expression
print(one)                                    # the condition, its value and its multiplier
one.divergence                                # 0.6016 nats from p
one.priced.expected_size()                    # 12.91: the new pricing, of which everything above can be asked again

try:
    scfg.count_conditions(p, [scfg.Expect.total_size() <= 2])       # the shortest derivation has 3 nodes
except scfg.RefusedConditions as err:
    print(err)                                # no law on derivations meets the count conditions ...
    assert all(c.verify() for c in err.chain) # the proof, checked in exact arithmetic
```

The [tour in the guide](docs/GUIDE.md#a-10-minute-tour) goes on from here: fit a corpus, mask a production and undo it,
join two grammars, sweep the grammar of Python.

## What is certified, and what is a float reading

The book's theorems are exact; the package computes in IEEE doubles. Three kinds of answer come back, and each docstring
says which it is.

| kind | what it means | examples |
|---|---|---|
| **certified** | checked with the rounding of every float operation counted against it, or in exact arithmetic: the statement holds for the exact law | `p.certificate().bracket` and `.subcriticality`; every reader named `…_bracket`; every "finite" or "infinite"; the repeat fraction of a stage of Laps; the refusal of impossible conditions |
| **float reading** | a formula of the book evaluated in doubles, from solved charges whose residual is at most `1e-10`: good to many digits, with no proof of how many; near a critical law about as many digits are lost as the expected size has (at a mean size of a million, some six of sixteen) | `p.solved_charge`, `p.probabilities`, `p.entropy()`, `p.expected_size()`, `p.divergence(q)` |
| **estimate** | read from draws or found by a search, and said to be so | `Drawer.importance`, `measure.string_entropy`, `measure.max_entropy_at_radius` where its certificate says `"none"` |

Where the floats cannot settle a yes or no (the expected size of a law within about `1e-13` of critical, say), the package
raises `scfg.Undecided` with the numbers and does not guess; a report that also holds other readings answers `None` to that
question. A number that a search found or that no check covers says so in the printed report (`certified=False`,
`certificate.kind == "none"`). Every error it raises on purpose is a `scfg.ScfgError` that says what
failed and what to do; an argument of the wrong kind may still end in Python's own `TypeError`.

## Scale and limits

One core, seconds; the method, the other bases, the slower measurements and the synthetic grammars are in
[docs/SCALE.md](docs/SCALE.md).

| grammar | rules | productions | price | sample 1000 | entropy | stages of a sweep to count 100 |
|---|---|---|---|---|---|---|
| C | 276 | 554 | 0.02 | 0.01 | <0.01 | 2.8 |
| Java | 344 | 689 | 0.03 | 0.03 | <0.01 | 1.2 |
| Python 3.14 | 418 | 725 | 0.03 | 0.02 | <0.01 | 2.2 |
| PL/SQL | 5,208 | 12,119 | 0.46 | 0.03 | 0.04 | 12 |

- **Built for grammars of thousands of rules.** A construction that would multiply the grammar past its memory limit (4 GiB
  by default) is refused with its numbers before it starts.
- **Statements, not files.** Parsing and EM on sentences are the book's constructions carried out as stated, a reference
  and no trainer for treebanks: one round of EM takes about 6 ms for an English sentence of five words at a small grammar
  and 0.4 s for a statement of Java of 41 tokens; a program of thousands of tokens is out of reach.
- **Near the edge the answers stop.** Close to a critical law, or to the end of a sum's convergence, the answer is
  `Undecided`, not a guess.
- **Some searches take minutes**: the most probable derivations of a law with a heavy tail, a few of the measurements on a
  grammar of thousands of rules. The guide and the docstrings name them, and the limits they take.

## Where everything else is

| you want | read |
|---|---|
| the manual: loading, pricing, laws of your own, drawing, sweeps, measuring, fitting, targets, structure changes, your own charges, countable grammars, recursive programs, the types, the keywords, the errors | [docs/GUIDE.md](docs/GUIDE.md) |
| timings, memory and limits | [docs/SCALE.md](docs/SCALE.md) |
| one function | `help(scfg.Sweep)`; `help(scfg)` lists the modules |
| scripts to run | `examples/sweep_tour.py`, `examples/laps.py`, `examples/scale_check.py`, `examples/timings.py` |
| grammars to try | `grammars/`: small ones, and C, Java, PL/SQL and Python 3.14 under `grammars/real/`; `grammars/README.md` names each |
| the map of the code | [ARCHITECTURE.md](ARCHITECTURE.md) |
| the guarantees, G1 onward | `docs/GUARANTEES.md`; each has its tests under `tests/guarantees/` |
| a label such as I.10: its number in the book, its title, its Lean theorem | `docs/BOOK_LABELS.tsv`, and [how to look one up](docs/GUIDE.md#where-this-comes-from) |
| running the tests | [docs/TESTS.md](docs/TESTS.md) |

The book states, the Lean 4 library `priced-grammars` proves, this package computes; version 0.1.0 of the package goes with
release 0.1.0 of the library. To cite it, use `CITATION.cff`. The licence is Apache 2.0 (`LICENSE`); the four ANTLR grammars
under `grammars/real/antlr/` keep their own, listed in `NOTICE`.
