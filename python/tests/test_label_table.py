"""The two shipped label tables agree with each other, and every Lean name in them names a declaration of the Lean library.

`docs/BOOK_LABELS.tsv` and `docs/BOOK_ITEMS.tsv` are generated from the book's sources. The first lists, for every label
the book prints, the full Lean names of its statement; the second lists the items that stand under one clause letter
(`I.2(a)`, its first of two, printed as `1.2(a1)`), each with the Lean names of its own statement. Where the Lean
library is on this host (`lean_index.package_dir`) each of those names must be one of its declarations or a theorem of
its `Book/` layer; without the library that test skips.
"""

from __future__ import annotations

import collections
import pathlib
import re

import lean_index
import pytest

DOCS = pathlib.Path(__file__).resolve().parents[1] / "docs"


def table(name):
    """The rows of `docs/<name>` as dicts: the columns are read by name, so a new column changes nothing here."""
    lines = [line.split("\t") for line in (DOCS / name).read_text(encoding="utf-8").splitlines() if line and not line.startswith("#")]
    assert all(len(line) == len(lines[0]) for line in lines), f"{name}: a row with another number of columns"
    return [dict(zip(lines[0], line)) for line in lines[1:]]


def test_label_table_lean_names_resolve():
    index = lean_index.tree_index()
    if index is None:
        pytest.skip(lean_index.SKIP_REASON)
    known, _, _ = lean_index._index(str(index))
    stated = [(row["label"], row["lean"]) for row in table("BOOK_LABELS.tsv") if row["status"] == "printed"]
    items = [(row["registry_clause"], row["lean"]) for row in table("BOOK_ITEMS.tsv")]
    assert stated and items
    missing = [(label, n) for label, lean in stated + items for n in map(str.strip, lean.split(",")) if n and n not in known]
    assert not missing, missing[:20]


def test_the_items_stand_under_printed_labels_and_carry_their_ordinal():
    """Every row of the table of items stands under a printed label, and no ordinal from 1 to its clause's number of items is
    missing. Its printed mark is its clause letter: alone where the printed statement has one item under that letter, else
    with a number (`1.2(a1)`), no mark twice. (An item that is a whole clause of the registry has no row here.)"""
    def base(label):
        return re.sub(r"[(′″‴].*$", "", label)

    printed = {base(row["label"]) for row in table("BOOK_LABELS.tsv") if row["status"] == "printed"}
    ordinals, marks, wrong = collections.defaultdict(set), collections.defaultdict(list), []
    for row in table("BOOK_ITEMS.tsv"):
        clause, ordinal, of = row["registry_clause"], int(row["ordinal"]), int(row["of"])
        letter = clause[clause.rindex("(") + 1:-1]
        mark = re.fullmatch(rf"(.*)\({re.escape(letter)}(\d*)\)", row["printed"])
        if base(clause) not in printed or not mark:
            wrong.append((clause, ordinal, row["printed"]))
            continue
        marks[row["volume"], mark[1], letter].append(mark[2])
        ordinals[clause, of].add(ordinal)
    wrong += [(clause, of, sorted(seen)) for (clause, of), seen in ordinals.items() if seen != set(range(1, of + 1))]
    wrong += [(*key, seen) for key, seen in marks.items()
              if seen != [""] and ("" in seen or len({*seen}) != len(seen))]
    assert ordinals and not wrong, wrong[:20]
