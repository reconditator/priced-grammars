"""L1 test infrastructure: the `slow` marker and cached sweep stages shared by the G24/G25/G63-G67/G79 files.

`pytest_configure` here is imported into `conftest.py` (one line) so the marker is registered without touching
`pyproject.toml`. Stage computation costs 10-30 s each, so every stage a test file needs is built once per
session by `stage(...)` and cached.
"""

import functools

import pytest

import scfg
from scfg.sweep import Sweep


def pytest_configure(config):
    config.addinivalue_line("markers", "slow: test (or its fixture) takes more than ~5 s; deselect with -m 'not slow'")


slow = pytest.mark.slow

# the sweep instances used by the L1 files: (grammar text, budget, eta)
INSTANCES = {
    # non-rigid linear reach, two exits and two stays: cheap skeleton, flat base
    "lin2": ('S -> "a" S | "b" S | "c"', 0.05, 0.05),
    # binary branching (Catalan counting sequence)
    "cat": ('S -> S S | "a"', 0.1, 0.1),
    # a rigid reach with one derivation per size
    "rigid": ('S -> "a" S | "b"', 0.1, 0.1),
}


@functools.cache
def sweep(name):
    text, budget, eta = INSTANCES[name]
    g = scfg.Grammar.from_text(text)
    return g, Sweep(g, budget=budget, eta=eta)


@functools.cache
def stage(name, count):
    """The stage of instance `name` containing draw `count` (computed once per session)."""
    return sweep(name)[1].stage(count)
