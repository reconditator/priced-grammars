# Verification

What the package proves about itself, and how to check it from a clean machine. `checks/check.sh` runs the
build and then: the two axiom records and the check of the built environment (`scripts/EnvCheck.lean`), the
forbidden-token scan with the import fence, the check of the generated files and of the printed counts, the README's
example (compared with `scripts/ReadmeExample.lean`, which is compiled), and the check of the names the documentation
quotes (`scripts/DocNames.lean`). The container of the repository runs the same with every dependency pinned; the CI
workflow runs the same after its build, plus `lake lint` (batteries' `runLinter` over the library). The checks that take
longer are described under *The longer checks*.

## The axiom records

`PricedGrammars/Audit.lean` is a list of `#print axioms` commands, one per declaration of the index
`corpus/tree_index.txt`, and `Book/Audit.lean` is the same record for the statement layer, one line per theorem of
`Book/`, generated from its sources. Both are command files, not `module`s: each begins with a plain import of its
library, declares nothing, is imported by no roll-up (every `#print axioms` emits a message on each build), and is run
on its own after the build:

```
lake env lean lean/PricedGrammars/Audit.lean      # at the top of the repository
lake env lean lean/Book/Audit.lean
```

`#print axioms` reports rather than fails, so the guarantee is a cross-check. Read the output untruncated, and require
two things.

- The number of reports equals the number of commands, `grep -c '^#print axioms' lean/PricedGrammars/Audit.lean`. The
  pattern is anchored at the start of the line because the phrase also occurs in the prose of the file's docstring.
  Lean wraps long axiom lists over several lines, so the reports (`depends on axioms:` and
  `does not depend on any axioms`) are counted on the whitespace-joined output, not line by line. If the two numbers
  disagree, something is truncating the output.
- Every axiom reported is one of `propext`, `Classical.choice` and `Quot.sound`. This is a whitelist: it rejects
  `sorryAx`, the axiom that `native_decide` adds for each use (at Lean `v4.33.0` a name ending in
  `._native.native_decide.ax_1_1` or the like, not `Lean.ofReduceBool`), and any other axiom that a declaration of
  the record depends on, whatever its name.

**What the records leave out.** The index has the declarations with a public name, some of them auxiliaries the compiler
generates (such as `.congr_simp`); it has no private declaration, no recursor and none of the names Lean marks as
internal. An axiom that only such a declaration uses is in no report of the two records. The next check has no such gap.

## The check of the built environment

`scripts/EnvCheck.lean` imports the two built libraries and reads them as Lean stored them. The `audit` command runs it
after the two records. It fails on:

- an axiom beyond the three that any constant of a module of `PricedGrammars` or `Book` is, or depends on. It starts from
  every constant of those modules (private, unsafe and internal ones too, used or not) and follows the constants
  that types and values name, through mathlib and Lean. So it finds an unused private theorem proved by
  `native_decide`, a `private unsafe axiom`, and a `sorry` or an axiom that the text of the file does not show, for
  instance one that a macro writes;
- a module of `PricedGrammars.Classical`, or its hub, that imports a module of `PricedGrammars` outside it, or of
  `Book`. It reads the imports the compiler recorded, so the form in which the import was written does not matter;
- a nonempty file under `PricedGrammars/` or `Book/` that no loaded module comes from: nothing imports it, so
  the build did not read it. The two axiom records are excepted.

It does not check the stored proofs again: that they are proofs rests on the kernel's check when the library was built.

## The forbidden-token scan

Run in `lean/` (the pattern is the one `checks/check.sh` uses). Exit status 1 (no match)
is the passing result:

```
FENCE_RE='\bsorry\b|\badmit\b|^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((public|private|protected|meta|unsafe|noncomputable)[[:space:]]+)*axiom\b'
grep -rEn "$FENCE_RE" PricedGrammars/ PricedGrammars.lean Book/ Book.lean
```

It matches three things:

- the word `sorry`;
- the word `admit`;
- an `axiom` declaration at the start of a line, behind any number of attributes (`@[...]`) and any of the
  modifiers `public`, `private`, `protected`, `meta`, `unsafe` and `noncomputable` (`public` and `meta` are declaration
  modifiers of the module system; every library file is a Lean `module`).

It reads text, and is the quick look that needs no build: an `axiom` behind another command on its line
(`set_option … in axiom`), or a `sorryAx` in a term, passes it and is caught by the check of the built environment.

The token scan is word-bounded (`\b`), so identifiers such as `axiomatic` do not trip it, but prose does: a comment or
docstring that uses the English word "sorry" or "admit" is reported like a tactic. Prose in the library avoids both
words. The scan covers the library (`PricedGrammars/` and its roll-up) and the statement layer (`Book/` and its
roll-up), and no other directory of the repository.

A `sorry` is only a warning to `lake build`, so the build alone does not reject it; the scan reports it from
the sources, and the two checks above reject `sorryAx` in the compiled declarations.

## The Classical import fence

`Classical/` is general mathematics stated in mathlib's namespaces, and it must stay independent of the grammar
library: no module under it, nor its hub, imports a `PricedGrammars` module outside `Classical/`. Two checks hold
this. The `fence` command scans the text after the token scan: a line that imports a module of the package passes only
when it is one import of a module of `PricedGrammars.Classical`, behind any of `public`, `private` and `meta` and with
or without `all`. Any other module of the package is reported, in whatever form the line imports it, and so are
the bare `import PricedGrammars` and a second import on one line. An import broken over two lines passes the text and is caught by the check of the built
environment, which reads the imports the compiler recorded. No match is the passing result:

```
IMPORT_RE='\bimport[[:space:]]+(all[[:space:]]+)?(PricedGrammars|Book)\b'
CLASSICAL_RE='^[^:]*:[0-9]+:((public|private|meta)[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?PricedGrammars\.Classical(\.[^[:space:]]+)?[[:space:]]*(--.*)?$'
grep -rEn "$IMPORT_RE" PricedGrammars/Classical/ PricedGrammars/Classical.lean | grep -vE "$CLASSICAL_RE"
```

## Proving a fence can fail

A check that cannot fail reports clean on every input. Before trusting a clean result, run the check on a line
known to be dirty and see it report (with `FENCE_RE` set as above):

```
printf 'public axiom bad : False\n' | grep -cE "$FENCE_RE"
```

prints `1`. Two ways a check silently stops failing:

- **Escaped pipes.** Inside a Markdown table the alternation bars of the pattern must be escaped as `\|` to
  render, and GNU `grep -E` reads `\|` as a literal pipe character: the escaped pattern matches nothing and
  always reports clean. Copy the pattern from a code block, never from a table.
- **Truncating filters.** Piping `lake` or the audit through `head`, `tail` or a `grep` that caps its output
  can hide exactly the line being checked for, and a capped count can coincide with the expected one. Run
  `lake` directly, and count the full output.

## Building the right package

Confirm the working directory before building: inside `.lake/packages/mathlib`, `lake build` builds mathlib
and reports success, which looks the same as the library building.

## Generated files

Four committed files are generated from the built package or its sources and are checked rather than trusted:

- `corpus/tree_index.txt`, the declaration index (`scripts/TreeIndex.lean`, run over the compiled library);
- `PricedGrammars/Audit.lean`, the library's axiom record (`scripts/audit_regen.py`, from the index);
- `Book/Audit.lean`, the statement layer's axiom record (`scripts/book_audit_regen.py`, from the `Book/` sources);
- `docs/BOOK_LABELS.md`, the table from the labels of the statements to the theorems of `Book/` (`scripts/book_labels.py`,
  from the docstring heads).

`scripts/check_generated.sh` regenerates all four into a temporary directory and compares them with the committed
copies, exiting non-zero on any difference; `checks/check.sh generated` runs it, and so do the full check and
the CI. To regenerate after a change: `lake build PricedGrammars Book`, then the four commands named above, in
`lean/` (`lake -d .. env lean scripts/TreeIndex.lean` for the first; `python3` is the only requirement beyond Lean).

The counts printed in the README, the changelog and `docs/ARCHITECTURE.md` (modules, declarations, statements, the
modules of each folder, the import picture) are computed by `scripts/doc_counts.py`. `scripts/check_generated.sh` ends
with `python3 scripts/doc_counts.py --check`, which fails when a printed count differs from the computed one, when the
hub of a folder does not import a file of it, when a file or a folder lies under `PricedGrammars/` beside the thirteen
folders, their hubs and the axiom record, and when the hub does not name a module of its folder (`Classical/` and
`Witness/`, whose hubs list a selection, excepted). Without `--check` the script rewrites the pages.

## The names the documentation quotes

`scripts/DocNames.lean` reads the README, the changelog, the pages under `docs/` (the generated label table apart),
the roll-up's docstring and the folder hubs, against the built library. It fails on:

- a code span, also one broken over two lines, that quotes a dotted name, a name with underscores or a name with
  capitals inside it which is no declaration, namespace or module, nor a part of the name of one; when the span goes on
  after the name, its dotted names that begin with a capital and its names with underscores are read in the same way;
- a path of the form folder/module that is no module, and a path to a file that is not there, in code spans and in
  command blocks;
- in a `lean` block: any name that is neither in the library or mathlib nor bound in the block; a theorem that does
  not exist, or is not in the module named in the comment above it; a hypothesis or an argument the theorem does not
  have; an explicit hypothesis of the theorem that the page leaves out; and a structure whose fields are not those
  printed.

It does not read a one-word name without capitals inside it (`mass`), nor in code spans a name with underscores that is
shorter than eight characters or has a part of one letter (`m_p`), nor in `lean` blocks a word of one or two letters.
A dead name that is also a part of a live one passes. A dotted name whose first part begins with a lower-case letter or
has one or two letters is read as dot notation on a variable: each later part is looked up by itself, so a wrong
combination of live parts passes. In the prose, a module printed beside a name is looked up, but not compared with
the module the name is in. The text of a hypothesis or of a conclusion is not compared with
the theorem's, and nothing is said about the sentences around the names.

## The longer checks

`checks/check.sh long` runs seven more, each also by its own name. They need the built package, and write only under
`.lake/checks/` at the top of the repository. `checks/README.md` says what each reads, what it cannot see, and which faults are planted to show that it
can fail.

- `lint`: every linter of batteries and every style linter of mathlib, over every module.
- `headers`: every module docstring has the sections *Main results*, *Modeling decisions* and *Scope*.
- `imports`: every import line is used by its module and is public only where it has to be.
- `docstrings`: the declaration names the docstrings quote exist.
- `duplicates`: no statement stands under two names.
- `hypotheses`: the assumptions of every statement of `Book/` can hold together, shown by an instance.
- `unread`: a hypothesis that no proof reads is on a list, with its reason in the docstring of the theorem.

## The container

The `Dockerfile` at the top of the repository fixes the tools: the base image by digest, elan by version and by the sha256
of its release tarball, the Lean toolchain named in `lean-toolchain`, and the Python packages by version. The image holds
nothing else. The repository is mounted when the container runs, and `validate.sh` works in that folder, as the user who
owns it. BuildKit (the default builder) is required.

```
docker build -t priced-grammars .                       # from the top of the repository
docker run --rm -v "$PWD":/repo priced-grammars         # the quick validation: this package's checks, the Python tests, the links
docker run --rm -v "$PWD":/repo priced-grammars full    # with the longer checks
docker run --rm -v "$PWD":/repo priced-grammars lean    # this package's checks alone
```

The first run fetches the dependencies at the exact revisions recorded in `lake-manifest.json` (`lake update` is never run)
with mathlib's prebuilt oleans, and compiles both libraries. All of it goes into `.lake/`, so a later run compiles only what
has changed; without `.lake/` everything is fetched and compiled again. Temporary files are in `.lake/container/`, the
logs in `validation/`. Use a clone of its own for the container: what it compiles was compiled at the path `/repo`.

The olean cache is a hosted convenience, not part of what is fixed: every source stays at its recorded
revision whether or not the cache answers. If the prebuilt oleans cannot be fetched, the run stops rather than compile
mathlib without a word; `docker run -e ALLOW_SOURCE_BUILD=1 …` compiles mathlib from its sources instead. That
takes hours and much memory rather than minutes, and gives the same verification result, with mathlib
elaborated locally rather than taken from its CI's binaries.

## Time and space

Measured on a desktop computer with 20 cores, with ten processes at once:

- the image: 3 minutes; 5 GB on disk;
- `.lake/`: 15 GB for mathlib and the other dependencies, 6 GB for the library, 5 GB more during the download;
- the first quick validation: 46 minutes, 33 of them to compile the library, 10 the Python tests, 2 the generated files,
  1 the axioms; a later one, with nothing to compile: 14 minutes. The download depends on the connection;
- the longer checks of this package: `lint` 30 minutes, `hypotheses` 21, `unread` 12, `imports` 2, the others seconds; the
  slow Python tests 7. The full validation of a compiled library: 85 minutes.

Lean takes 1 to 3 GB for each file at work, and `unread` 9 GB in one process.
On a two-core CI runner expect a few hours for a cold build.
