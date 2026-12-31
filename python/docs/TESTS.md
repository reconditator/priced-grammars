# Running the tests

Install the tested environment with `pip install -r requirements-lock.txt -e .`, or looser bounds with
`pip install -e ".[test]"`. Then:

```
python -m pytest -n auto                             # unit, guarantee and document tests, without the slow and timing ones (~9 min with 11 processes)
python -m pytest -n auto -m "slow and not timing"    # only the slow tests (~8 min with 11 processes)
python -m pytest -m timing                           # the wall-clock budgets: run alone, on an idle machine, without -n
python -m pytest -m ""                               # everything
```

**What skips without the Lean library.** The checks of Lean names in seven files (`tests/test_lean_citations.py`,
`test_named.py`, `test_structure_recorded.py`, `test_label_table.py`, `test_near_a_wall.py`, and under `tests/guarantees`
those of G38 and G98) skip unless `PRICED_GRAMMARS` names the library or it stands beside this folder (`../lean`, as in the
repository); a `PRICED_GRAMMARS` set to a directory that is not the library fails the tests.

**The lint.** `ruff check scfg examples tools tests` is clean under the configuration in `pyproject.toml`
(the pinned environment has ruff; `pip install -e ".[dev]"` installs it alone).
