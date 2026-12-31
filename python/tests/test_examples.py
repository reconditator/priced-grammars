"""The examples run: each script under `examples/` starts and parses its arguments, and runs to the end within small
limits; what takes longer than a few seconds is `slow`."""

from __future__ import annotations

import csv
import itertools
import json
import pathlib
import subprocess
import sys

import pytest

EXAMPLES = pathlib.Path(__file__).resolve().parents[1] / "examples"


def _run(*args: str, timeout: int) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, *args], cwd=EXAMPLES.parent, capture_output=True, text=True, timeout=timeout)


@pytest.mark.parametrize("script", ["laps.py", "scale_check.py", "sweep_tour.py", "timings.py"])
def test_example_starts(script):
    r = _run(str(EXAMPLES / script), "--help", timeout=120)
    assert r.returncode == 0, r.stderr[-800:]
    assert "usage" in r.stdout.lower() or "sweep" in r.stdout.lower()


def test_laps_writes_a_row_per_stage_up_to_the_limit(tmp_path):
    r = _run(str(EXAMPLES / "laps.py"), "branching", "--bases", "unit", "--upto", "10", "--draw-upto", "10",
             "--out", str(tmp_path), timeout=300)
    assert r.returncode == 0, r.stderr[-800:]
    rows = list(csv.DictReader((tmp_path / "branching.csv").open(encoding="utf-8")))
    assert rows and [int(x["stage"]) for x in rows] == list(range(len(rows)))
    assert max(int(x["last"]) for x in rows) <= 10


@pytest.mark.slow
def test_the_extras_of_laps_stop_at_the_limit(tmp_path):
    r = _run(str(EXAMPLES / "laps.py"), "acyclic", "--extras", "--upto", "10", "--draw-upto", "10",
             "--out", str(tmp_path), timeout=600)
    assert r.returncode == 0, r.stderr[-800:]
    assert len(list(tmp_path.glob("extras_*.csv"))) >= 3


def test_scale_check_times_the_operations_asked_for():
    r = _run(str(EXAMPLES / "scale_check.py"), "50,100", "--no-real", "--no-profile", "--only", "load", timeout=300)
    assert r.returncode == 0, r.stderr[-800:]
    assert "size 100: {'rules': 101" in r.stdout and "certificate" in r.stdout and "FAIL" not in r.stdout


@pytest.mark.slow
def test_sweep_tour_runs():
    r = _run(str(EXAMPLES / "sweep_tour.py"), timeout=600)
    assert r.returncode == 0, r.stderr[-800:]
    assert "enumeration" in r.stdout and "probability:" in r.stdout


@pytest.mark.slow
def test_laps_example_writes_its_table(tmp_path):
    r = _run(str(EXAMPLES / "laps.py"), "right_linear", "--upto", "100", "--draw-upto", "50", "--out", str(tmp_path), timeout=600)
    assert r.returncode == 0, r.stderr[-800:]
    with open(tmp_path / "right_linear.csv", encoding="utf-8", newline="") as fh:
        rows = list(csv.DictReader(fh))
    assert {row["base"] for row in rows} == {"diversity", "unit"}
    for base in ("diversity", "unit"):
        stages = [row for row in rows if row["base"] == base]
        assert [int(row["stage"]) for row in stages] == list(range(len(stages))) and len(stages) >= 3
        for before, after in itertools.pairwise(stages):
            assert int(after["first"]) == int(before["last"]) + 1  # the stages follow one another
        for row in stages:
            assert float(row["reading_lower"]) <= float(row["reading_upper"]) <= float(row["budget"]) and row["met"] == "True"


@pytest.mark.slow
def test_timings_example_prints_its_tables():
    r = _run(str(EXAMPLES / "timings.py"), "operations", "sweep", "sentences", "--grammars", "c", "--no-synthetic", timeout=900)
    assert r.returncode == 0, r.stderr[-800:]
    rows = [[cell.strip() for cell in line.strip("|").split("|")] for line in r.stdout.splitlines() if line.startswith("|")]
    headers = [row for row in rows if row[0] == "grammar"]
    assert len(headers) == 3 and [row[0] for row in rows].count("C") == 1 + 4  # one row of operations, one per base
    width = 0
    for row in rows:  # every row is as wide as its header, and every cell but the machine's memory is filled
        width = len(row) if row[0] == "grammar" else width
        assert len(row) == width and all(row[:-1])
    documented = (EXAMPLES.parent / "docs" / "SCALE.md").read_text(encoding="utf-8")
    for row in headers[:2]:
        assert "| " + " | ".join(row) + " |" in documented


@pytest.mark.slow
def test_scale_check_example_writes_its_table(tmp_path):
    out = tmp_path / "scale.json"
    r = _run(str(EXAMPLES / "scale_check.py"), "10,20", "--no-real", "--no-profile", "--only", "price,sample",
             "--json", str(out), timeout=600)
    assert r.returncode == 0, r.stderr[-800:]
    table = json.loads(out.read_text(encoding="utf-8"))
    assert table["sizes"] == [10, 20] and set(table["table"]) == {"10", "20"}
    for size in table["table"].values():
        operations = {name: row for name, row in size.items() if name != "shape"}
        assert "price" in operations and all(row["status"] == "ok" for row in operations.values())
