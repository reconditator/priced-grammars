/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Book.ChapterI
public import Book.ChapterII
public import Book.ChapterIII
public import Book.ChapterIV
public import Book.ChapterV
public import Book.ChapterVI
public import Book.ChapterVII
public import Book.ChapterIX

/-!
# The book's results as Lean theorems

This layer states the results of the book *Stochastic Context-Free Grammars and the Harmonic Mean*
as Lean theorems, one theorem per clause, in eight files by subject (namespace
`PricedGrammars.Book.Chapter<N>`). The numeral `<N>` begins the labels of a file's statements; it is
not a chapter number of the printed book, whose chapters are numbered 1 to 21; the chapters named
below hold all but a few of a file's statements. Each theorem's docstring is the printed statement,
and each theorem is proved by `exact` with a term that names declarations of the library
`PricedGrammars`: the theorem is the library's result assembled into the book's sentence. The layer
imports the library and the library never imports it. "The program", in these docstrings, is the
book's word for the operations on a priced grammar and their guarantees — what the library proves
and what the book's reference implementation runs.

* `Book.ChapterI` — Pricing (printed chapters 1 to 3).
* `Book.ChapterII` — Measurement (printed chapters 4 and 9).
* `Book.ChapterIII` — Computing the pricing (printed chapter 5).
* `Book.ChapterIV` — Charges from below (printed chapter 6).
* `Book.ChapterV` — The sweep (printed chapter 12).
* `Book.ChapterVI` — Estimation and tuning (printed chapters 10 and 11).
* `Book.ChapterVII` — Structure (printed chapters 7, 8 and 13).
* `Book.ChapterIX` — Countable skeletons (printed chapters 14 to 21).

Each file's header gives its standing conventions (`## Modeling decisions`) and what it does not
state (`## Scope`).
-/
