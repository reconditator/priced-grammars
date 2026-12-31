"""Every guarantee test quotes its guarantee verbatim.

Each `tests/guarantees/test_gNN_*.py` opens with `Guarantee GNN (quoted):` and an indented block holding the
guarantee's sentence in straight double quotes. The quoted text must be a verbatim excerpt of guarantee `GNN`'s
entry in `docs/GUARANTEES.md`, compared with whitespace collapsed,
backticks and the test's own `GNN.` prefix dropped, and curly quotes straightened; an elision `…` inside the quote
may skip part of the entry, each piece around it verbatim. A file whose header names another guarantee's number
(`Guarantee G40 (quoted):` in `test_g41_*`) is checked against that guarantee.
"""

from __future__ import annotations

import pathlib
import re

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
GUARANTEES = ROOT / "tests" / "guarantees"
HEAD = re.compile(r"Guarantee G(\d+) \((?:[^)]*, )?quoted(?:, [^)]*)?\):\s*\n((?:[ \t]+\S.*\n|[ \t]*\n(?=[ \t]+\S))+)")
QUOTE = re.compile(r'"([^"]+)"', re.S)


GUARANTEES_DOC = ROOT / "docs" / "GUARANTEES.md"


def normal(text: str) -> str:
    text = text.replace("`", "").replace("“", '"').replace("”", '"').replace("’", "'")
    return re.sub(r"\s+", " ", text).strip()


def entries(path: pathlib.Path) -> dict[int, str]:
    """G number -> the normalised text of its entry (the bullet and its continuation lines)."""
    section = path.read_text(encoding="utf-8")
    out: dict[int, str] = {}
    current = None
    for line in section.splitlines():
        m = re.match(r"- \*\*G(\d+)\.\*\*\s*(.*)", line)
        if m:
            current = int(m.group(1))
            out[current] = m.group(2)
        elif current is not None and line.startswith("  ") and line.strip():
            out[current] += " " + line.strip()
        elif not line.strip() or not line.startswith(" "):
            current = None
    return {g: normal(t) for g, t in out.items()}


def quotes():
    for path in sorted(GUARANTEES.glob("test_g*.py")):
        n = int(re.match(r"test_g(\d+)_", path.name).group(1))
        text = path.read_text(encoding="utf-8")
        head = HEAD.search(text)
        if head is None:
            yield pytest.param(path.name, n, None, id=path.name)
            continue
        n = int(head.group(1))
        for q in QUOTE.findall(head.group(2)):
            q = re.sub(r"^G\d+\.\s*", "", normal(q))
            yield pytest.param(path.name, n, q, id=f"{path.name}:G{n}")


@pytest.mark.parametrize("name, g, quote", list(quotes()))
def test_quote_is_verbatim(name, g, quote):
    assert quote is not None, f"{name} has no 'Guarantee GNN (quoted):' block"
    text = entries(GUARANTEES_DOC).get(g)
    assert text is not None, f"docs/GUARANTEES.md has no G{g}"
    for piece in (p.strip(" .,;") for p in quote.split("…")):  # an elision `…` may skip part of the entry
        assert piece in text, f"{name}: not verbatim in G{g}:\n  piece: {piece[:200]}\n  entry: {text[:200]}"
