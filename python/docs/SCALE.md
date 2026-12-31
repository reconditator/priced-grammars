# Timings, memory and limits

The package is tested at thousands of rules. Every system is solved one strongly connected component at a time over the
condensation, with sparse matrices; a construction that multiplies the grammar (the sweep's tables, CONSTRAIN, depth
limits, products) estimates its memory first and is refused with the numbers, never a raw `MemoryError`.

**How the tables are measured.** Each row runs in a process of its own, on one core with one math thread
(`OPENBLAS_NUM_THREADS=1`); the times are wall-clock seconds and the memory is the peak of the whole process. `python
examples/timings.py` measures and prints every table of this file again (about an hour; name a table to print that
one). *Synthetic* are the grammars of `examples/scale_check.py`: chains of components, large linear and branching
cycles, 2 to 5 references per production.

## The common operations

| grammar | rules | productions | load | price | sample 1000 | entropy | mask + undo | 20 most probable | flat base | stages to count 100 | peak memory |
|---|---|---|---|---|---|---|---|---|---|---|---|
| C | 276 | 554 | <0.01 | 0.023 | 0.013 | <0.01 | 0.069 | 0.21 | 0.06 | 2.8 | 139 MiB |
| Java | 344 | 689 | <0.01 | 0.031 | 0.028 | <0.01 | refused | 0.17 | 0.088 | 1.2 | 111 MiB |
| Python 3.14 | 418 | 725 | 0.01 | 0.034 | 0.016 | <0.01 | 0.11 | 2.3 | 1.6 | 2.2 | 432 MiB |
| PL/SQL | 5,208 | 12,119 | 0.38 | 0.46 | 0.033 | 0.039 | 1.1 | 2.4 | 23 | 12 | 535 MiB |
| synthetic | 1,001 | 5,690 | 0.14 | 0.26 | 0.34 | <0.01 | 0.37 | (see below) | 4.2 | 4.3 | 281 MiB |
| synthetic | 10,001 | 55,510 | 3 | 1.7 | 0.28 | 0.04 | 4.8 | (see below) | 22 | 38 | 1,947 MiB |

- *price* solves at the step charge and equal shares, and *entropy* reads one linear system.
- *mask + undo* masks the last production and undoes it. On Java that leaves a rule not productive, so it is refused, which
  is the answer.
- *flat base* is, on Python, PL/SQL and the synthetic grammars, `g.flat_base()`, nearly all of it the search for the
  base's parameter. On C and Java that search ends in a refusal (`Unrepresentable`) after 2 to 4 s, and the time in
  the table is the build alone of the flat law at the parameter the refusal names, `FlatBase(err.parameter)`.
- *stages to count 100* are the laws of the stages of `Sweep(g)`, at the unit base, through count 100; building the sweep
  comes on top (*sweep built* [below](#the-sweep-from-every-base)).
- On Python most of the memory is the search for the 20 most probable derivations.

## The slower measurements

Each solves a nonlinear system twenty times or more, where *entropy* solves one linear system. Equal shares, step charge;
`max_entropy` at nine tenths of the pricing's own expected charge.

| grammar | `discovery_exponent` | `pressure(p, 1)` | `pressure(p, 0)` | `uniform_node_label_law` | `equipartition_interval` | `max_entropy` |
|---|---|---|---|---|---|---|
| C | 1 | 0.76 | 1.6 | 1.1 | 15 | 4.3 (refused) |
| Java | 2 | 2.8 | 4.6 | 1.5 | 39 | 8.7 (refused) |
| Python 3.14 | 1.6 | 2.4 | 13 | 1.8 | 38 | 17 |
| PL/SQL | 14 | 25 | 35 | 29 | 338 | 76 |

On C and Java `max_entropy` is refused (`SolveFailed`) because the expected charge asked for is out of reach of double
precision: it is attained only within rounding of the abscissa of convergence.

`measure.covering_time` solves `2^k − 1` systems for `k` productions: about 2 s at its limit `k = 14` on a grammar of
two rules. `measure.equipartition_interval(p)` reads fifteen pressures, two for each of its seven steps and one more;
`steps=(1e-2, 1e-4)` asks for five, and its answer is as certified and less tight.

## The sweep from every base

At the budget `δ = 0.01`. *Sweep built* is everything before the first stage: naming the base, pricing it, and `Sweep`
reading its law and preparing its size tables. It is therefore more than *price* above, also at the unit base (on
PL/SQL most of it is the size tables); and on the flat rows it holds the search for the flat base's parameter once on
C and Java, where it ends in the refusal, and twice on Python and PL/SQL, where a first search asks whether the base
is refused and the sweep's own build searches again. Then come the stages' laws through count 100, and from there to
count 1,000; the mean of 20 draws at each; the frontier `𝒥` (the size from which a stage's law keeps the base's odds);
and the median size of the 20 draws at count 1,000.

| grammar | base | sweep built | stages to 100 | to 1,000 | draw at 100 | draw at 1,000 | `𝒥` at 100 / 1,000 | median size at 1,000 | peak memory |
|---|---|---|---|---|---|---|---|---|---|
| C | unit | 0.4 | 2.8 | 0.81 | 0.84 ms | 1.1 ms | 170 / 213 | 62 | 140 MiB |
| C | flat | 2.5 | 1.7 | 0.62 | 11 ms | 24 ms | 40 / 43 | 350 | 117 MiB |
| C | Diversity | 0.33 | 0.097 | 0.089 | 7.7 ms | 8 ms | 1 / 1 | 232 | 94 MiB |
| C | imported | 0.45 | 2.8 | 0.83 | 0.85 ms | 1.1 ms | 170 / 213 | 62 | 143 MiB |
| Java | unit | 0.43 | 1.2 | 0.5 | 0.41 ms | 0.42 ms | 65 / 57 | 19 | 115 MiB |
| Java | flat | 3.9 | 1.2 | 0.54 | 0.32 ms | 0.34 ms | 28 / 33 | 17 | 109 MiB |
| Java | Diversity | 0.42 | 0.43 | 0.41 | 1 ms | 0.91 ms | 35 / 38 | 36 | 104 MiB |
| Java | imported | 0.5 | 1.2 | 0.49 | 0.4 ms | 0.42 ms | 65 / 57 | 19 | 116 MiB |
| Python 3.14 | unit | 0.48 | 2.2 | 0.72 | 1.6 ms | 1.3 ms | 129 / 102 | 38 | 137 MiB |
| Python 3.14 | flat | 3.4 | 1.7 | 0.65 | 2.2 s | 1.2 s | 43 / 46 | 14,876 | 600 MiB |
| Python 3.14 | Diversity | 0.54 | 0.12 | <0.01 | 56 ms | 50 ms | 1 / 1 | 1,722 | 107 MiB |
| Python 3.14 | imported | 0.58 | 2.2 | 0.74 | 1.7 ms | 1.2 ms | 129 / 102 | 38 | 141 MiB |
| PL/SQL | unit | 6.8 | 12 | 21 | 0.62 ms | 0.7 ms | 129 / 257 | 27 | 881 MiB |
| PL/SQL | flat | 49 | 4.3 | 1.8 | 5 ms | 0.54 ms | 21 / 23 | 13 | 310 MiB |
| PL/SQL | Diversity | 7.8 | 19 | 0.08 | 3.2 s | 2.9 s | 1 / 1 | 50,501 | 641 MiB |
| PL/SQL | imported | 8.6 | 12 | 21 | 0.6 ms | 0.68 ms | 129 / 257 | 27 | 895 MiB |

- *imported* is the unit base's law brought back through `import_probabilities` at the step charge: the same law at another
  charge, so the same stages.
- The flat rows of C and Java measure the flat law at the largest certified parameter; the flat base itself is refused
  there.
- The draws of the flat base on Python carry the giants of its tail; the Diversity base's draws are its large programs.
- The sweep spends its time choosing each stage's law, not drawing (a draw is about 20 µs a node), and the cost depends on
  the base's law as much as on the grammar's size: on C and Python the Diversity base meets the budget with the base alone.

## Sentences

The time of `scfg.sentence_counts([w])(p)`, the expected production uses given one sentence `w`: what one round of EM does
for each sentence, and about what `scfg.surprisal` or `span_form` takes.

| grammar | 5 tokens | 11 tokens | 20 tokens | 41 tokens |
|---|---|---|---|---|
| expressions (3 rules) | 4.9 ms | 7 ms | 11 ms | 21 ms |
| ambiguous sums (1 rule) | 4.1 ms | 7.6 ms | 19 ms | 67 ms |
| a small English (8 rules) | 5.5 ms | 9.4 ms | 17 ms | 54 ms |
| a statement of Java (314 rules) | 24 ms | 52 ms | 121 ms | 418 ms |

The sentences are `x + x + …`, `she saw with the dog …` and `return this + this + … ;`. The time grows with the number of
ways to cut each stretch of the sentence into parts that the rules spell: up to the cube of the length for a production of
two references between which no token stands, as in the ambiguous sums, and close to the length where the tokens leave
one way. A Java class of 101 tokens takes about 0.6 s and one of 371 tokens about 3 s and 270 MiB; there is no path to files of
thousands of tokens. Ten rounds of EM on 200 sentences drawn from the small English at equal shares (3.4 words on
average, the longest 13) take about 11 s. This is the book's construction carried out as stated, one priced grammar per
sentence and round: a reference to check a parser against, not a trainer for a treebank.

## Limits worth knowing

- **The probability order** settles its answer only when the mass beyond some size falls below the `k`-th probability found.
  On a near-critical grammar (the synthetic ones, whose size law has a heavy tail) that size is far out: on the synthetic
  grammar of 1,001 rules the 20 most probable were not settled after 10 minutes.
  `scfg.enumeration.ProbabilityOrder(p, max_seconds=60)` bounds the search; past it the search is refused with its numbers.
- **Memory** is checked before every construction that multiplies the grammar: past the limit (4 GiB by default;
  `max_memory=`, `max_productions=`) the operation is refused with its numbers.
- **Growth.** `examples/scale_check.py` times every public operation on a size ladder of synthetic grammars, fits growth
  exponents and profiles any operation that grows faster than the problem warrants. The whole ladder takes hours;
  `python examples/scale_check.py 250,500,1000 --no-real --only load` takes about half a minute.
