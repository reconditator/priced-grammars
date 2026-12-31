"""The documents and the packaging say what is so: the names, the numbers and the files a reader meets first.

README and the guide show every public name in an example that `test_readme.py` runs, and the attribute paths the documents
write (`scfg.certify.verify`) work after `import scfg` alone; the version is one number everywhere; the pinned
environment covers every Python that `pyproject.toml` promises; and the source archive holds what its own tests read.
"""

from __future__ import annotations

import ast
import importlib
import json
import pathlib
import re
import subprocess
import sys
import tomllib

import pytest

import scfg

ROOT = pathlib.Path(__file__).resolve().parents[1]
PYPROJECT = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
DOCUMENTS = ("README.md", "ARCHITECTURE.md", "CHANGELOG.md", "docs/TESTS.md", "CITATION.cff", "NOTICE", "docs/GUIDE.md",
             "docs/SCALE.md", "grammars/README.md", "grammars/real/README.md")
PAGES = [d for d in DOCUMENTS if d.endswith(".md")]
BLOCK = re.compile(r"```python\n(.*?)\n```", re.S)


def read(name: str) -> str:
    return (ROOT / name).read_text(encoding="utf-8")


# -- the names -------------------------------------------------------------------------------------------


def test_the_examples_show_every_public_name():
    code = "\n".join(BLOCK.findall(read("README.md")) + BLOCK.findall(read("docs/GUIDE.md")))
    names = [*scfg.__all__, "enumerate"]
    assert [n for n in names if not re.search(rf"\b{re.escape(n)}\b", code)] == []


def test_the_attribute_paths_in_the_documents_work_after_import_scfg():
    paths = {m for f in PAGES for m in re.findall(r"\bscfg((?:\.[A-Za-z_]+)+)", read(f))}
    code = ("import sys, scfg\nfor path in sys.stdin.read().split():\n    value = scfg\n    try:\n"
            "        for name in path.strip('.').split('.'):\n            value = getattr(value, name)\n"
            "    except AttributeError:\n        print(path)\n")
    run = subprocess.run([sys.executable, "-c", code], input="\n".join(sorted(paths)), capture_output=True, text=True,
                         check=True, cwd=ROOT, timeout=300)
    missing = []
    for path in run.stdout.split():  # a module below a subpackage may be named by its import path
        try:
            importlib.import_module("scfg" + path)
        except ModuleNotFoundError:
            missing.append(path)
    assert len(paths) >= 60 and missing == []


def test_star_import_leaves_the_builtins_alone():
    namespace: dict = {}
    exec("from scfg import *", namespace)
    import builtins
    assert [n for n in namespace if hasattr(builtins, n) and not n.startswith("__")] == []
    assert callable(scfg.enumerate) and "enumerate" in dir(scfg)
    assert not {"annotations", "importlib"} & set(dir(scfg))


# -- the documents ---------------------------------------------------------------------------------------


def slug(heading: str) -> str:
    return re.sub(r"[^\w\- ]", "", heading.lower()).replace(" ", "-")


def prose(name: str) -> str:
    return re.sub(r"```.*?```", "", read(name), flags=re.S)


@pytest.mark.parametrize("name", PAGES)
def test_the_links_of_a_document_lead_somewhere(name):
    """A link names a file beside the document, a heading of that file, or both; `path#heading` as GitHub reads it."""
    broken = []
    for target in re.findall(r"\]\(\s*([^)\s]+)\)", prose(name)):
        if target.startswith("http"):
            continue
        path, _, heading = target.partition("#")
        file = (ROOT / name).parent / path if path else ROOT / name
        if not file.exists():
            broken.append(target)
        elif heading and heading not in map(slug, re.findall(r"^#+ (.*)$", prose(str(file)), re.M)):
            broken.append(target)
    assert broken == []


def test_the_contents_list_names_every_section_in_order():
    text = prose("docs/GUIDE.md")
    listed = re.findall(r"\[([^\]]+)\]\(#", text.split("**Contents.**")[1].split("\n\n")[0])
    assert listed == re.findall(r"^## (.*)$", text, re.M)


@pytest.mark.parametrize("name", DOCUMENTS)
def test_the_documents_cite_the_book_by_its_labels(name):
    """A § is a section of ARCHITECTURE.md, inside that file; the book is cited by its labels, never by a section."""
    assert name == "ARCHITECTURE.md" or "§" not in read(name)


def test_a_cheaper_production_is_drawn_more_often_only_beside_another():
    """What "Price it" in the guide says: strictly more often at a rule with two productions or more; at a rule with
    one production the probability stays 1."""
    p = scfg.Grammar.from_text('S -> A "x" | "y"\nA -> "a" S').price()
    alone = p.recharge({("A", 0): -1.0})
    assert alone.probability("A", 0) == pytest.approx(1.0, abs=1e-15)
    beside = p.recharge({("S", 0): -1.0})
    assert beside.probability("S", 0) > p.probability("S", 0)


def test_files_named_in_the_documents_exist():
    named = {f for d in DOCUMENTS for f in re.findall(
        r"`((?:docs|tests|examples|grammars|tools)/[\w./-]+|[A-Z]+\.md|[\w-]+\.(?:toml|txt|cff))`", read(d))}
    assert len(named) >= 15
    assert [f for f in sorted(named) if not (ROOT / f).exists()] == []


def test_the_example_of_the_architecture_runs(monkeypatch):
    monkeypatch.chdir(ROOT)
    blocks = BLOCK.findall(read("ARCHITECTURE.md"))
    assert len(blocks) == 1
    exec(compile(blocks[0], "ARCHITECTURE:block", "exec"), {"__name__": "architecture"})


# -- the version and the environments ---------------------------------------------------------------------


def test_one_version_everywhere():
    version = PYPROJECT["project"]["version"]
    assert scfg.__version__ == version
    assert re.search(r"^version: (\S+)$", read("CITATION.cff"), re.M).group(1) == version
    assert re.findall(r"^## (\S+)", read("CHANGELOG.md"), re.M)[0] == version


def test_the_licence_is_an_spdx_expression_with_its_files():
    """The form that setuptools builds from version 77 on; the table form `{text = ...}` is deprecated."""
    project = PYPROJECT["project"]
    assert project["license"] == "Apache-2.0"
    assert all((ROOT / f).is_file() for f in project["license-files"])
    assert not any(c.startswith("License ::") for c in project["classifiers"])  # refused beside an expression


def test_the_pinned_environment_covers_every_supported_python():
    """Every line of the lock applies as pip reads it: one version of each package at each Python the classifiers name,
    within the bounds of `pyproject.toml`."""
    requirements = pytest.importorskip("packaging.requirements")
    lock = [requirements.Requirement(line.split("#")[0]) for line in read("requirements-lock.txt").splitlines()
            if line.split("#")[0].strip()]
    pythons = [c.rsplit(" ", 1)[1] for c in PYPROJECT["project"]["classifiers"] if re.search(r":: 3\.\d+$", c)]
    assert PYPROJECT["project"]["requires-python"] == ">=" + pythons[0]
    extras = PYPROJECT["project"]["optional-dependencies"]
    wanted = [requirements.Requirement(r) for r in PYPROJECT["project"]["dependencies"] + extras["test"] + extras["dev"]]
    for python in pythons:
        env = {"python_version": python, "python_full_version": python + ".0"}
        pins = [(r.name.lower(), str(r.specifier)[2:]) for r in lock if r.marker is None or r.marker.evaluate(env)]
        assert len(dict(pins)) == len(pins), python
        for need in wanted:
            assert need.specifier.contains(dict(pins)[need.name.lower()]), (python, need.name)


# -- the source archive -----------------------------------------------------------------------------------


def test_the_manifest_takes_what_the_tests_read():
    """The manifest grafts the folders the tests open and names the documents they check."""
    manifest = read("MANIFEST.in")
    grafted = set(re.findall(r"^graft (\S+)", manifest, re.M))
    assert {"docs", "grammars", "tests"} <= grafted
    named = set(re.search(r"^include (.*)$", manifest, re.M).group(1).split())
    automatic = {"README.md", "LICENSE", "NOTICE", "pyproject.toml", "MANIFEST.in"}  # setuptools adds these itself
    assert {f for f in named | automatic if not (ROOT / f).exists()} == set()
    beside = {d for d in DOCUMENTS if d.partition("/")[0] not in grafted}
    assert {*beside, "LICENSE", "pyproject.toml", "requirements-lock.txt"} <= named | automatic
    for folder in ("examples", "tools"):
        assert re.search(rf"^recursive-include {folder} \*\.py$", manifest, re.M)


# -- the example grammars -----------------------------------------------------------------------------------


def test_every_example_grammar_is_named_and_reads_as_text():
    """`grammars/README.md` has a row for each file, and no token is a directive of another program (`<{...}>`)."""
    files = [f for f in sorted((ROOT / "grammars").iterdir()) if f.is_file() and f.suffix != ".md"]
    rows = re.findall(r"^\| `([^`]+)` \|", read("grammars/README.md"), re.M)
    assert sorted(rows) == sorted([f.name for f in files] + ["real/"])
    for f in files:
        tokens = {t for q in scfg.Grammar.load(f).productions for t in q.content.tokens}
        assert [t for t in tokens if t.startswith("<{")] == [], f.name


def test_a_draw_of_the_small_python_grammar_is_laid_out_as_python():
    """By the function of `grammars/README.md`; the order of `INDENT` and `NEWLINE` is what that file says."""
    namespace: dict = {}
    exec(BLOCK.findall(read("grammars/README.md"))[0], namespace)
    draws = scfg.Grammar.load(ROOT / "grammars" / "python_smallfunc.json").price().sample(300, seed=1)
    for d in draws:
        ast.parse(namespace["layout"](d.tokens))
    assert {b for d in draws for a, b in zip(d.tokens, d.tokens[1:]) if a == "INDENT"} == {"NEWLINE"}
    real = scfg.Grammar.load(ROOT / "grammars" / "real" / "python.json")
    assert {p.body[k - 1] for p in real.productions for k, s in enumerate(p.body) if s == "INDENT"} == {"NEWLINE"}


# -- the examples -------------------------------------------------------------------------------------------


@pytest.mark.parametrize("script", ["laps.py", "scale_check.py", "timings.py"])
def test_the_examples_start_where_there_is_no_resource_module(script):
    """`resource` is a module of Unix alone: without it the scripts start and leave their memory column empty."""
    code = ("import runpy, sys\nsys.modules['resource'] = None\nsys.argv = [sys.argv[1], '--help']\n"
            "runpy.run_path(sys.argv[0], run_name='__main__')")
    run = subprocess.run([sys.executable, "-c", code, str(ROOT / "examples" / script)], capture_output=True, text=True,
                         cwd=ROOT, timeout=120)
    assert run.returncode == 0 and "usage" in run.stdout, run.stderr[-800:]


def test_the_json_example_writes_valid_json():
    g = scfg.Grammar.load(ROOT / "grammars" / "json_value.json")
    sweep = scfg.Sweep(g, budget=0.05)
    texts = [d.text for (_, d), _ in zip(sweep.draws(seed=1), range(300))]
    texts += [d.text for d in scfg.enumerate(g, 0, 300)]
    for text in texts:
        json.loads(text)
    assert {"0", "10"} <= set(texts) and "00" not in texts
