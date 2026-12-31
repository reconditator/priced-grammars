"""Every Lean name the package cites resolves in the Lean tree index or the Book layer (the drift guard).

A docstring or comment anywhere under `scfg/` or `tests/` that writes `PricedGrammars.<…>` names a shipped
declaration, a shipped module, a namespace of one, or a theorem of the statement layer `Book/`; and every Lean-shaped backticked token of two or
more dotted components in `scfg/`, `examples/`, `tools/`, `tests/`, `README.md`, `docs/GUIDE.md` and `ARCHITECTURE.md` (short forms
such as `Matrix.spectralRadius_le_of_mulVec_le` included) is one of those by full name or the dotted
suffix of exactly one (`lean_index.scan`, which also says how Python names are told apart). The index
is the Lean library's `corpus/tree_index.txt` (`lean_index.package_dir`: `$PRICED_GRAMMARS`, else a checkout
beside this repository); without it the tests skip with a reason that
names the variable and the path looked for, and they FAIL when a variable names a directory that is not the library.
"""

import pathlib
import re

import lean_index
import pytest

import scfg

NAME = re.compile(r"PricedGrammars(?:\.[A-Za-z_][A-Za-z0-9_']*)+")




def test_every_cited_lean_name_resolves():
    index = lean_index.tree_index_or_skip()

    known, _, _ = lean_index._index(str(index))  # the library's index and the Book layer's declarations
    root = pathlib.Path(scfg.__file__).resolve().parent
    paths = sorted(root.rglob("*.py")) + sorted((root.parent / "tests").rglob("*.py"))
    missing = {}
    cited = 0
    for path in paths:
        for name in set(NAME.findall(path.read_text(encoding="utf-8"))):
            cited += 1
            if name not in known:
                missing.setdefault(name, []).append(str(path.relative_to(root.parent)))
    assert cited >= 100, cited
    assert not missing, missing


def test_every_lean_shaped_token_resolves():

    root = lean_index.PYTHON_ROOT
    paths = [p for sub in ("scfg", "examples", "tools", "tests") for p in sorted((root / sub).rglob("*.py"))
             if p.name not in ("lean_index.py", "test_book_labels.py")]  # their docstrings hold example tokens
    paths += [root / "README.md", root / "docs" / "GUIDE.md", root / "ARCHITECTURE.md"]
    found = lean_index.scan(paths)
    if found is None:
        pytest.skip(lean_index.SKIP_REASON)
    missing, cited = found
    assert cited >= 200, cited
    assert not missing, missing
