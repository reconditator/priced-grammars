"""The Lean tree index and the citation scan the citation tests share (`test_lean_citations.py`,
`test_named.py`, `test_structure_recorded.py`).

A *Lean-shaped token* is a backticked dotted identifier of two or more components, `Foo.bar_baz`,
`Matrix.spectralRadius_le_of_mulVec_le`, `PricedGrammars.TreeSystem.treeTotal_le_ofReal_of_postfixed`,
that is not a Python name of this package and not a file name. It RESOLVES when it is a declaration, a
module or a namespace of one in the index (by full name), or the dotted suffix of exactly one of them.

Python names are told apart from the source itself, not by a list: a token whose head is lowercase is a
Python module, variable or attribute path (Lean namespaces are capitalised; the few lowercase namespaces
of the index, such as `spectrum`, are still checked); a token whose head is a Python class of
`python/` and whose second component is an attribute of that class (a method, a class-level name, a
dataclass field or an attribute its methods set on `self`) is that attribute. `NOT_LEAN` lists the few
capitalised Python names the source cannot tell (see each entry).
"""

from __future__ import annotations

import ast
import collections
import functools
import os
import pathlib
import re

PYTHON_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOKEN = re.compile(r"`([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)+)`")
FULL = re.compile(r"PricedGrammars(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
FILE_SUFFIXES = {"py", "md", "toml", "json", "lean", "txt", "tsv", "csv", "g4", "yml", "yaml", "cfg", "ini", "cff"}

# Capitalised tokens that are Python but that the source cannot tell apart from a Lean name.
NOT_LEAN: set[str] = {
    "Grammar.C_cut",  # a dense view `Grammar.__getattr__` builds on first use (scfg/grammar.py)
    "G_A.pruned",     # a local variable's attribute (the support grammar's pruned orphans; scfg/cut.py)
}


SIBLING = PYTHON_ROOT.parent / "lean"
INDEX = pathlib.Path("corpus") / "tree_index.txt"


class LeanPathError(AssertionError):
    """A variable names the Lean library but the directory it names is not one: the citation tests FAIL with it
    (a misconfigured guard must not pass as a skip)."""


def _is_package(cand: str | pathlib.Path) -> bool:
    return (pathlib.Path(cand) / INDEX).is_file()


def package_dir() -> pathlib.Path | None:
    """The Lean library `priced-grammars`, or None when it is not on this host. A directory counts when it holds the
    declaration index `corpus/tree_index.txt`. The rule (everything the tests read ships or skips: a fresh clone
    without the Lean passes):

    - `$PRICED_GRAMMARS` set: it must name the library, else `LeanPathError` (the tests fail, never skip);
    - else the folder `lean/` beside this one, its place in the repository;
    - else None: the tests skip with `SKIP_REASON`, which names the variable and the path looked for.
    """
    named = os.environ.get("PRICED_GRAMMARS")
    if named:
        if not _is_package(named):
            raise LeanPathError(f"PRICED_GRAMMARS={named!r} is not the Lean library: no {INDEX} there")
        return pathlib.Path(named)
    if _is_package(SIBLING):
        return SIBLING
    return None


SKIP_REASON = (f"the Lean tree index is not on this host: PRICED_GRAMMARS is not set and no checkout holds "
               f"{SIBLING / INDEX} (set PRICED_GRAMMARS to the priced-grammars library to run this check)")


def tree_index() -> pathlib.Path | None:
    """The library's declaration index `corpus/tree_index.txt`, or None (the citation tests then skip with
    `SKIP_REASON`); `LeanPathError` when a variable names a directory that is not the library."""
    pkg = package_dir()
    return pkg / INDEX if pkg else None


def tree_index_or_skip() -> pathlib.Path:
    """`tree_index()`, or a pytest skip with `SKIP_REASON` (a misconfigured variable fails instead)."""
    import pytest

    index = tree_index()
    if index is None:
        pytest.skip(SKIP_REASON)
    return index


@functools.cache
def _index(path: str) -> tuple[frozenset, dict, frozenset]:
    """`(known, suffixes, heads)`: every declaration, module and namespace prefix of one; the full names
    each dotted suffix names; the first components of the names (namespaces) of the index."""
    known: set[str] = set()
    for line in pathlib.Path(path).read_text(encoding="utf-8").splitlines():
        cols = line.split("\t")
        if len(cols) < 3 or line.startswith("#"):
            continue
        known.add(cols[2])
        parts = cols[1].split(".")
        known.update(".".join(parts[:k]) for k in range(1, len(parts) + 1))
    for name in book_declarations(pathlib.Path(path).parent.parent / "Book"):
        parts = name.split(".")
        known.update(".".join(parts[:k]) for k in range(1, len(parts) + 1))
    suffixes: dict[str, set[str]] = collections.defaultdict(set)
    heads = set()
    for name in known:
        parts = name.split(".")
        if len(parts) > 1:  # the namespace a citation would start with
            heads.add(parts[1] if parts[0] == "PricedGrammars" and len(parts) > 2 else parts[0])
        for k in range(1, len(parts)):
            suffixes[".".join(parts[k:])].add(name)
    return frozenset(known), dict(suffixes), frozenset(heads)


def book_declarations(book: pathlib.Path) -> set[str]:
    """The full names of the statement layer's declarations (`Book/Chapter*.lean`, not in the index): every
    `theorem`/`lemma`/`def` at a line start, under the `namespace` lines above it."""
    out: set[str] = set()
    for path in sorted(book.glob("Chapter*.lean")) if book.is_dir() else []:
        stack: list[str] = []
        for line in path.read_text(encoding="utf-8").splitlines():
            m = re.match(r"namespace\s+([\w.]+)", line)
            if m:
                stack.append(m.group(1))
                continue
            m = re.match(r"end\s+([\w.]+)\s*$", line)
            if m and stack and stack[-1].endswith(m.group(1)):
                stack.pop()
                continue
            m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|instance)\s+([\w.']+)", line)
            if m:
                out.add(".".join(stack + [m.group(1)]))
    return out


def declarations(path: pathlib.Path) -> set[str]:
    """The declaration names of the index (column 2)."""
    return {line.split("\t")[1] for line in path.read_text(encoding="utf-8").splitlines() if line.count("\t") >= 2}


@functools.cache
def python_classes() -> dict[str, frozenset]:
    """Every class defined under `python/` (outside the virtual environment) with its attribute names."""
    attrs: dict[str, set[str]] = collections.defaultdict(set)
    for path in PYTHON_ROOT.rglob("*.py"):
        if ".venv" in path.parts:
            continue
        try:
            tree = ast.parse(path.read_text(encoding="utf-8"))
        except SyntaxError:
            continue
        for node in ast.walk(tree):
            if not isinstance(node, ast.ClassDef):
                continue
            names = attrs[node.name]
            for item in ast.walk(node):
                if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and item is not node:
                    names.add(item.name)
                elif isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name):
                    names.add(item.target.id)
                elif isinstance(item, ast.Assign):
                    names.update(t.id for t in item.targets if isinstance(t, ast.Name))
                if isinstance(item, ast.Attribute) and isinstance(item.value, ast.Name) and item.value.id in ("self", "cls"):
                    names.add(item.attr)
    return {k: frozenset(v) for k, v in attrs.items()}


def lean_shaped(token: str, lean_heads: frozenset) -> bool:
    parts = token.split(".")
    if token in NOT_LEAN or parts[-1] in FILE_SUFFIXES:
        return False
    if parts[0][:1].islower() or parts[0][:1] == "_":
        return parts[0] in lean_heads  # a Python path, unless the index has that lowercase namespace
    cls = python_classes().get(parts[0])
    return not (cls is not None and parts[1] in cls)


def scan(paths, full_only: bool = False) -> tuple[dict[str, list[str]], int]:
    """`(unresolved, cited)`: every Lean-shaped token (with `full_only`, every full
    `PricedGrammars.…` name) in `paths` that does not resolve, with the files citing it, and the
    number of distinct (file, token) citations checked. Skips (returns None) without the index."""
    path = tree_index()
    if path is None:
        return None
    known, suffixes, heads = _index(str(path))
    missing: dict[str, list[str]] = {}
    cited = 0
    for p in paths:
        text = pathlib.Path(p).read_text(encoding="utf-8")
        tokens = set(FULL.findall(text))
        if not full_only:
            tokens |= {t for t in TOKEN.findall(text) if lean_shaped(t, heads)}
        for t in tokens:
            cited += 1
            if t in known or len(suffixes.get(t, ())) == 1:
                continue
            missing.setdefault(t, []).append(str(pathlib.Path(p).relative_to(PYTHON_ROOT)))
    return missing, cited
