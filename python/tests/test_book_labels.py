"""Every book label the package cites names a statement the book prints (`docs/BOOK_LABELS.tsv`).

A *book label* is `I.10`, `II.D7`, `V.39(a)`, `VII.42′`: a Part numeral, a number (`D` for a definition), optional
clause letters and primes. The package cites the registry's keys (`I.10`, `II.D7`, `V.39(a)`, `VII.42′`), not the
numbers the book prints (Chapter 4, Theorem 4.13). `docs/BOOK_LABELS.tsv`, generated from the book's sources, lists
every key with its kind, its status, the number and the volume the book prints it under, and its Lean names. A key
cited in `scfg/`, `tests/`, `examples/`, `tools/`, `README.md`, `docs/GUIDE.md` or `ARCHITECTURE.md` must resolve there — by its exact label, or by its parent
`<chapter>.<number>` when the cite adds clause letters the table does not split out. A label whose every row is
withdrawn, archived or unfunded may be cited only on a line that says so (`withdrawn`, `archived`, `attic`, `stretch`,
`unfunded`, `not claimed`).
"""

from __future__ import annotations

import collections
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[1]
LABEL = re.compile(r"(?<![\w.])([IVX]+)\.(D?\d+)((?:\([a-z′]+\))*)([′″‴]*)")
SAID_SO = re.compile(r"withdrawn|archived|attic|stretch|unfunded|not claimed|retired|pulled", re.I)
PUBLIC = ("scfg", "tests", "examples", "tools")
DOCS = ("README.md", "docs/GUIDE.md", "docs/SCALE.md", "ARCHITECTURE.md")


TABLE = ROOT / "docs" / "BOOK_LABELS.tsv"


def rows(path: pathlib.Path) -> dict[str, set[str]]:
    """label -> the statuses of its rows in the label table."""
    out: dict[str, set[str]] = collections.defaultdict(set)
    header = None
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        cols = line.split("\t")
        if header is None:
            header = cols
            continue
        row = dict(zip(header, cols))
        out[row["label"]].add(row["status"])
    return out


def base(label: str) -> str:
    return re.sub(r"[(′″‴].*$", "", label)


def cites():
    files = [p for sub in PUBLIC for p in sorted((ROOT / sub).rglob("*.py"))] + [ROOT / d for d in DOCS]
    for path in files:
        if path.name == pathlib.Path(__file__).name:
            continue
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for m in LABEL.finditer(line):
                yield str(path.relative_to(ROOT)), n, line, f"{m.group(1)}.{m.group(2)}{m.group(3)}{m.group(4)}"


def test_every_cited_book_label_resolves():
    known = rows(TABLE)
    bases = {base(label) for label in known}
    unresolved: dict[str, list[str]] = {}
    unsaid: dict[str, list[str]] = {}
    checked = 0
    for file, n, line, label in cites():
        checked += 1
        if label in known:
            statuses = known[label]
        elif base(label) in bases:
            statuses = set().union(*(s for l, s in known.items() if base(l) == base(label)))
        else:
            unresolved.setdefault(label, []).append(f"{file}:{n}")
            continue
        if statuses <= {"withdrawn", "archived", "unfunded"} and not SAID_SO.search(line):
            unsaid.setdefault(label, []).append(f"{file}:{n}")
    assert checked >= 3000, checked
    assert not unresolved, {k: v[:5] for k, v in unresolved.items()}
    assert not unsaid, {k: v[:5] for k, v in unsaid.items()}
