# Documentation

Read in this order.

| page | what it is for |
|---|---|
| [`ARCHITECTURE.md`](ARCHITECTURE.md) | the thirteen folders in reading order, the import picture, the shared engines, the conventions every module follows |
| [`MAIN_THEOREMS.md`](MAIN_THEOREMS.md) | the two halves of the library and the headline theorem of every subject, with its signature and the hypotheses that matter |
| [`DERIVATION_LAW.md`](DERIVATION_LAW.md) | how the law on derivations is built as a multitype branching process, and what is proved about it |
| [`DRAWING_LAYER.md`](DRAWING_LAYER.md) | draw laws on the labelled copy, the sweeps, conditionals and mixtures, and parsing by theorem |
| [`BOOK_LABELS.md`](BOOK_LABELS.md) | the table from the labels of the statements to the theorems of `Book/` (generated) |
| [`GLOSSARY.md`](GLOSSARY.md) | the words of the docstrings, each with its definition, its Lean name and its module |
| [`DESIGN_DECISIONS.md`](DESIGN_DECISIONS.md) | the one rule (what enters a grammar), where the formalisation departs from the obvious rendering, the relation to mathlib |
| [`VERIFICATION.md`](VERIFICATION.md) | the axiom records, the forbidden-token scan, the generated-files check, the longer checks, the container, and how to run them |

The hubs `PricedGrammars/<Folder>.lean` are the maps of their folders, and every module's docstring states what it
establishes, its modeling decisions and its scope. The book that the library accompanies is *Stochastic
Context-Free Grammars and the Harmonic Mean*; `Book/` states its results as Lean theorems.

A docstring names the hypotheses that carry the mathematics; measurability, countability and decidability side
conditions are read from the statement.
