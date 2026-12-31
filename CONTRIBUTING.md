# Contributing

This repository is published as a fixed, citable work: a book, the Lean library that proves its results, and the Python package
that computes them. A tagged release builds and tests against pinned versions.

- **Pull requests are not accepted.** Changes are made by the author between releases.
- **Issues are welcome**: an error in a statement, a proof, a docstring or a page; a result the package computes wrongly; a
  citation that does not match the book or the library; a check or a test that fails on a clean machine. Please name the
  declaration, function or file, and give the command you ran, with the grammar if there is one.
- **The checks**: `bash validate.sh` runs them, and `bash validate.sh help` lists them. For the library alone,
  `lake exe cache get`, `lake build` and `bash lean/checks/check.sh`
  ([`lean/docs/VERIFICATION.md`](lean/docs/VERIFICATION.md)); for the package alone, see [`python/docs/TESTS.md`](python/docs/TESTS.md).
