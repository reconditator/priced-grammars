# Changelog

## v0.1.0 — 2026-12-31

First public release.

- The library `PricedGrammars`: 3,464 modules, 51,508 declarations (auxiliaries the compiler generates counted,
  private declarations not), in thirteen folders with a hub each; the general mathematics it needs under `Classical/`,
  stated in mathlib's namespaces.
- The statement layer `Book/`: the book's results as 5,352 Lean theorems, in eight files by subject, each proved from the
  library.
- Verification: two axiom records, a check of the axioms of every compiled declaration, a forbidden-token scan, a
  Classical import fence, a check of the generated files and of the printed counts, the README's example, and a check
  of the names the documentation quotes, run by `checks/check.sh`; the longer checks (lint, module headers, imports,
  docstring names, duplicate statements, the two checks of the hypotheses) are in `checks/`.
- Pinned to Lean `v4.33.0` and mathlib `v4.33.0`.
