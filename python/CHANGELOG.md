# Changelog

On the main branch since 0.1.0: the chance that a count, a height, a size or a coverage condition is met is read without
building the constrained grammar (`acceptance_probability`), so it also answers where that grammar would be too large; the
tables of a condition check their memory before they are built (`FoldTables`); the divergences of a lift and of a merge keep
their digits between nearly equal laws; the record of a word of changes prints on one line.

## 0.1.0

The first public release: the reference implementation of the book *Stochastic Context-Free Grammars and the Harmonic Mean*,
published with it and with release 0.1.0 of the Lean library `priced-grammars`. It holds:

**The core**

- Grammars from text, JSON or code, through a gate that admits only grammars in which every rule can finish (`Grammar`).
- Pricing: a charge on every production, a share vector, the solved charges and the probabilities they give
  (`PricedGrammar`). Every solve comes with a checked bracket around the exact answer, and every yes or no about finiteness
  with a certificate checked under outward rounding (`Certificate`, `scfg.certify`).
- Tables of your own: `recast` reads any table as a law that finishes, `import_probabilities` turns a safe one into the
  shares that price it exactly, and `scfg.phases`, `scfg.dial` and `scfg.domain` read a law without installing anything.

**Drawing**

- Samples, conditioned draws, windows, quotas, coverage and mixtures, with the density of every draw (`Drawer`).
- The ramp sweep and Laps, which draw ever more varied derivations under a budget of repeats (`Sweep`,
  `scfg.sweep.laps.Laps`), from the unit, the flat or the Diversity base, or from a law of your own.
- Enumeration by size and by probability, with exact ranks (`enumerate`, `Canonical`, `EnumerationSweep`).

**Measuring and fitting**

- Expected sizes, visits, variances, entropies, divergences, collisions, the discovery exponent and the enclosures of
  these (`scfg.measure`).
- Estimation from derivations or sentences, EM and its variants, split–merge training, certified decisions on an unknown
  source (`estimate`, `scfg.estimation`), and moves on the shares, all of them safe (`scfg.moves`, `tune`).
- Targets: the closest law that meets given conditions, or a certificate that none does (`count_conditions`,
  `scfg.target`).

**Changing the grammar**

- Masks, copies, merges, lifts, unions, compositions, products and constraints, each with its record and its undo
  (`scfg.structure`).
- Conditions on the words, and parsing as one of them (`YieldAutomaton`, `span_form`, `scfg.parse_by_theorem`).
- Your own charges, and the Diversity charge, which reads the pricing below (`DataCharge`, `ComponentCharge`,
  `DiversityCharge`).

**Beyond finite grammars**

- Countable grammars given by a finite description (`CountableGrammar`, `CountableLaw`), and recursive programs
  (`RecursiveChain`).

**With it**

- Tests of the book's guarantees (`tests/guarantees/`) and of its witness grammars at their exact values
  (`tests/witnesses/`), and a check of every cited label and, beside the Lean library, of every cited theorem.
- A manual whose every code block runs in the tests (`docs/GUIDE.md`), the timings and the limits (`docs/SCALE.md`), and
  scripts to run (`examples/`).
- Four grammars of real languages, C, Java, PL/SQL and Python 3.14, with the converter that made them from their ANTLR
  sources (`grammars/real/`, `tools/antlr2cfg.py`).
