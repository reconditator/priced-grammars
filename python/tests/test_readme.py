"""Every code block of README.md and of docs/GUIDE.md runs.

Each file is cut at its headings into sections. A section's ```python blocks run in order in one
fresh namespace, after the file's block marked `<!-- setup -->` (which defines `scfg` and `g`, in the guide also `p`), from
the package directory (`grammars/...` paths resolve). A section holding a block marked
`<!-- slow -->` is a slow test. ```text and other blocks are output or shell, not run. Where the comment behind an
expression opens with its value (`p.expected_size()  # 6.22`), the value must agree to the digits printed.
"""

import ast
import numbers
import os
import pathlib
import re

import numpy as np
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
FILES = ("README.md", "docs/GUIDE.md")
FENCE = re.compile(r"(<!-- (setup|slow) -->\s*\n)?```(\w*)\n(.*?)\n```", re.S)


def sections(file):
    """`(setup, [(heading, [(code, slow)])])`: the setup block of a file, and every heading with Python under it."""
    text = (ROOT / file).read_text(encoding="utf-8")
    setup = None
    out = []
    parts = re.split(r"^(#{2,3} .*)$", text, flags=re.M)
    heading = "(top)"
    for part in parts:
        if re.match(r"#{2,3} ", part):
            heading = part.strip("# ").strip()
            continue
        blocks = []
        for m in FENCE.finditer(part):
            mark, lang, code = m.group(2), m.group(3), m.group(4)
            if lang != "python":
                continue
            if mark == "setup":
                setup = code
                continue
            blocks.append((code, mark == "slow"))
        if blocks:
            out.append((heading, blocks))
    assert setup is not None, f"{file} has no <!-- setup --> block"
    return setup, out


SECTIONS = {file: sections(file) for file in FILES}


def _param(file, heading, blocks):
    marks = [pytest.mark.slow] if any(slow for _, slow in blocks) else []
    return pytest.param(file, blocks, id=f"{file}: {heading}", marks=marks)


def printed_value(comment):
    """The value a comment opens with, as `(source, ast node)`: the longest piece up to a `:`, `;`, `,`, `(` or the end
    that is a Python literal (`6.82, against …`, `{'S': 0.3}`, `0.5, False: …`); `...` stands for what is left out."""
    text = re.sub(r"(?<=\d)\.\.\.", "", comment.strip().lstrip("≈ ").replace("−", "-"))
    text = re.sub(r",\s*\.\.\.(?=[}\])])", "", text)
    for end in [len(text), *(m.start() for m in reversed(list(re.finditer(r"[:;,(]", text))))]:
        try:
            node = ast.parse(text[:end].strip(), mode="eval").body
            ast.literal_eval(node)
        except (SyntaxError, ValueError):
            continue
        return text[:end].strip(), node
    return None


def agrees(source, node, value):
    """`value` is what `node` says: numbers to the digits printed (one unit in the last: some are cut, not rounded), a
    sequence or a mapping entry by entry as far as it is printed."""
    if isinstance(node, (ast.Tuple, ast.List)):
        return (isinstance(value, (tuple, list, np.ndarray)) and len(node.elts) <= len(value)
                and all(agrees(source, n, v) for n, v in zip(node.elts, value)))
    if isinstance(value, tuple) and value:
        value = value[0]  # `3, and 15: …` behind a pair
    if isinstance(node, ast.Dict):
        return all(agrees(source, v, value[ast.literal_eval(k)]) for k, v in zip(node.keys, node.values))
    want = ast.literal_eval(node)
    if want is ...:
        return True
    if isinstance(want, (bool, str)) or want is None:
        return want == value
    if not isinstance(value, (numbers.Real, np.number)):
        return False
    mantissa, _, exponent = ast.get_source_segment(source, node).partition("e")
    digits = len(mantissa.partition(".")[2])
    room = 10.0 ** (int(exponent or 0) - digits) if "." in mantissa or exponent else 1e-9 * abs(want)
    return abs(want - value) <= room


def run(code, name, namespace):
    """Run a block statement by statement; an expression whose comment opens with a value must have that value. Returns
    how many were held against their comment and those that differ."""
    lines, checked, wrong = code.split("\n"), 0, []
    for statement in ast.parse(code).body:
        if not isinstance(statement, ast.Expr):
            exec(compile(ast.Module([statement], []), name, "exec"), namespace)
            continue
        value = eval(compile(ast.Expression(statement.value), name, "eval"), namespace)
        _, _, comment = lines[statement.end_lineno - 1].encode()[statement.end_col_offset:].decode().partition("#")
        printed = printed_value(comment)
        if printed is not None:
            checked += 1
            if not agrees(*printed, value):
                wrong.append(f"{ast.unparse(statement)}: the comment says {printed[0]}, the value is {value}")
    return checked, wrong


@pytest.mark.parametrize("file, blocks", [_param(f, h, b) for f, (_, found) in SECTIONS.items() for h, b in found])
def test_a_section_runs_and_prints_what_its_comments_say(file, blocks, monkeypatch):
    monkeypatch.chdir(ROOT)
    monkeypatch.setenv("OPENBLAS_NUM_THREADS", os.environ.get("OPENBLAS_NUM_THREADS", "1"))
    namespace: dict = {"__name__": "readme"}
    exec(compile(SECTIONS[file][0], f"{file}:setup", "exec"), namespace)
    for k, (code, _) in enumerate(blocks):
        _, wrong = run(code, f"{file}:block{k}", namespace)
        assert not wrong, "\n".join(wrong)


def test_a_comment_that_differs_from_its_value_is_found():
    assert run("1 / 3  # 0.3333", "", {}) == (1, []) and run("2, 3.25  # 2, 3.25: two values", "", {}) == (1, [])
    array = {"np": np}
    assert run("np.array([0.6, 0.4])  # [0.6, 0.4]", "", array) == (1, [])
    assert run("np.array([0.6, 0.4])  # [0.6, 0.3]", "", array)[1]
    assert run("1 / 3  # one third", "", {}) == (0, [])
    assert run("{'a': 1 / 3, 'b': 2}, True  # {'a': 0.333..., ...}, True", "", {}) == (1, [])
    for code in ("1 / 3  # 0.3343", "7  # 8", "1e-9  # 2.1e-9", "'in'  # 'out': no", "{'a': 1}  # {'a': 2, ...}"):
        assert len(run(code, "", {})[1]) == 1


def test_readme_is_a_front_page():
    """Short enough for ten minutes, with one worked example from a grammar to a target."""
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    assert len(text.splitlines()) <= 350
    assert [heading for heading, _ in SECTIONS["README.md"][1]] == ["One grammar, from the text to a target"]


def test_readme_sends_nobody_to_the_other_project_of_this_name():
    """PyPI's `scfg` is somebody else's: the README says so, and no document tells a reader to install by that name."""
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    assert "not from PyPI" in text.split("## Install")[1].split("\n## ")[0]
    for file in (*FILES, "docs/TESTS.md", "docs/SCALE.md"):
        for block in re.findall(r"^```\w*\n(.*?)^```", (ROOT / file).read_text(encoding="utf-8"), re.M | re.S):
            assert not re.search(r"pip install (?:-\S+ )*scfg\b", block), file


def test_the_guide_has_the_tour_first():
    text = (ROOT / "docs" / "GUIDE.md").read_text(encoding="utf-8")
    headings = re.findall(r"^## (.*)$", text, flags=re.M)
    assert headings[0] == "A 10-minute tour"
    tour = text.split("## A 10-minute tour")[1].split("\n## ")[0]
    assert len(re.findall(r"^### \d\. ", tour, flags=re.M)) == 6


@pytest.mark.parametrize("file", FILES)
def test_a_document_numbers_only_what_a_reader_can_look_up(file):
    """The book's labels and guarantee numbers may stand beside a claim anywhere; numbers of
    any other list appear nowhere."""
    text = (ROOT / file).read_text(encoding="utf-8")
    ids = re.findall(r"\b(?:D|S|P)-\d+\b|\bE-[IVX]+-\d+", text)
    assert ids == [], ids
