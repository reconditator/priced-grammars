# Stochastic Context-Free Grammars and the Harmonic Mean

**Probabilities for a recursive grammar that cannot run away: computed, not chosen.** A book in five volumes, a Lean 4 library
that proves its results, and a Python package that runs its operations.

## The idea

A context-free grammar writes a text by rules. Each rule offers a few productions, and a production may call other rules, or its own
rule again. A stochastic grammar chooses among them at random, with a probability on each: that is how one draws from a grammar, or
fits it to data. With the wrong probabilities a draw may never end.

Take one rule with two productions, `S → a | S S`: write an `a`, or call `S` twice. Give the two equal
probabilities, the obvious choice, and the average size of a draw is already infinite. Lean a little further toward `S S`,
and some draws never end. In a larger grammar the boundary runs through all the rules at once, and no single rule shows
where it is.

Here nobody picks the probabilities. Each production gets a *charge*, what it costs to use, and a *share*, how much it is
favoured among its rule's productions. Both are positive, and the shares of a rule add up to the number of its productions. When
every rule can finish, one equation, a harmonic mean at every rule, has exactly one positive solution, the *solved charges*, and the
probabilities are read off it:

$$\bar\Gamma(R) = \frac{n_R}{\sum_{p} m_p / \bar\Gamma(p)} \qquad\qquad P(p \mid R) = \frac{m_p \bar\Gamma(R)}{n_R \bar\Gamma(p)}$$

Here $m_p$ is the share of production $p$, $n_R$ the number of productions of rule $R$, and $\bar\Gamma(p)$ the charge of $p$ plus
the solved charges of the rules it calls, once for every call. For `S → a | S S`, with every charge and share at one, the solved charge of `S` is the
golden ratio, 1.618, and `a` is drawn with probability 0.809.

On every finite grammar whose rules can all finish, and at every positive charge and share:

- whichever rule it starts from, a draw finishes with probability one, at a finite expected size; call such probabilities *safe*;
- at any fixed charges, every safe table of positive probabilities comes from exactly one choice of shares, so nothing safe is lost;
- average two models, fit one to data, steer toward longer draws: when the step ends in shares, its result is safe again.

## Where to start

| You want to | Open |
|---|---|
| see the idea move | [An Overview of Pricing Recursion](https://reconditator.github.io/priced-grammars/pages/An%20Overview%20of%20Pricing%20Recursion.html), a tutorial with live figures |
| try a grammar of your own, with nothing to install | the [Grammar Calculator](https://reconditator.github.io/priced-grammars/pages/Grammar%20Calculator.html) |
| read the book | [the complete book](books/Stochastic%20Context-Free%20Grammars%20and%20the%20Harmonic%20Mean%20%28Complete%29.pdf) (PDF, 18 MB, about 3,000 pages): the core in six equations, the introduction and a map of the chapters are at the front |
| use it in Python | [`python/README.md`](python/README.md) |
| see the proofs | [`lean/README.md`](lean/README.md) |

The web pages open from the [site of this repository](https://reconditator.github.io/priced-grammars/). The same files lie in `pages/` and `books/`:
in a copy of the repository (*Code*, then *Download ZIP*, or a clone) they open without the network. The book's links to the
proofs open the library here on GitHub.

## The book

The five volumes in one, in two forms with the same text. Each result links to its proof in the library.

- [PDF](books/Stochastic%20Context-Free%20Grammars%20and%20the%20Harmonic%20Mean%20%28Complete%29.pdf)
- [Web page](https://reconditator.github.io/priced-grammars/books/Stochastic%20Context-Free%20Grammars%20and%20the%20Harmonic%20Mean%20%28Complete%29.html): one file that needs nothing beside it; the whole book takes some seconds to open

## The library

The repository is the Lean 4 package `priced-grammars`, over mathlib. [`lean/`](lean/README.md) holds the sources:
`PricedGrammars/` the mathematics, and `Book/` the book's results as theorems, clause by clause. Nothing is left unproved, and
no axiom is used beyond the three that mathlib rests on. What no machine can say is whether a definition means what the book
says it means; for that, read the statements.

## The Python package

[`python/`](python/README.md) is `scfg`: price a grammar and certify the result, measure and draw derivations, estimate shares
from data, change a grammar's structure. It needs Python 3.11 or later, NumPy and SciPy. Install it from here; the project of
the same name on PyPI is another one.

```sh
cd python
python -m venv .venv && . .venv/bin/activate
pip install -r requirements-lock.txt -e .
python -c 'import scfg; print(scfg.Grammar.from_text("S -> \"a\" | S S").price())'
```

## Checking it yourself

With Docker, from the top of the repository:

```sh
docker build -t priced-grammars .                       # the tools: Lean, Python and its packages
docker run --rm -v "$PWD":/repo priced-grammars         # the quick validation
docker run --rm -v "$PWD":/repo priced-grammars full    # the long one
```

or without it, with [elan](https://github.com/leanprover/elan) and the Python environment above: `bash validate.sh`, or
`bash validate.sh full`.

The quick validation compiles the library, asks which axioms every declaration depends on, looks for anything left unproved, runs
the Python tests and follows the links from the books into the library. On a desktop computer with 20 cores, ten of them at work, the first run took three
quarters of an hour, and later ones a quarter; the image takes 5 GB and the folder `.lake/` grows to 21 GB, with 5 GB more during
the download. The full one adds the linters, the slow tests and a search for statements whose assumptions contradict each other or
are never used. `bash validate.sh help` lists the steps, and [`lean/docs/VERIFICATION.md`](lean/docs/VERIFICATION.md) explains those of the library.

## Errors, citing, licence

Please open an issue if something is wrong: a statement, a value, a sentence, a check that fails. Pull requests are not accepted.
[`CITATION.cff`](CITATION.cff) says how to cite this work.

The Lean library and the Python package are under the Apache License 2.0 ([`LICENSE`](LICENSE)); four of the example grammars come
from the ANTLR collection and keep their own ([`python/NOTICE`](python/NOTICE)). The book, in every form under `books/`, and the two
interactive pages under `pages/` are not: they are copyright © 2026 Matthew T. Reynolds, all rights reserved. You are welcome to
download and read them, and to link to them.
