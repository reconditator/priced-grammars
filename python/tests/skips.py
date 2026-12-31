"""The skipped tests are counted, reason by reason.

A skipped test is not a failure and says nothing by itself, so a test that stops running is seen by nobody. `skips.tsv` holds,
for each of the two runs of the suite (`default`: the plain `pytest`; `slow`: `pytest -m "slow and not timing"`), every test file and
every reason (digits masked), how many tests skip there and why that is right:

    shape    the statement under test does not speak of this grammar (no loop, one rule, no critical law): always the same number
    machine  something is not on this machine (the Lean library, a drawing tool): the number, or none

A run fails when a reason is not in the table, or more tests skip for it than the table says; one of the two runs over
the whole suite fails too when fewer do (the table is then out of date). A part of a
run is held against that run's rows, any other selection against both runs' together.
After reading what changed, each new reason beside its test: `pytest --skips-write`, one of the two runs over the whole suite,
writes that run's rows again.
"""
import collections
import os
import re

HERE = os.path.dirname(os.path.realpath(__file__))
TABLE = os.path.join(HERE, "skips.tsv")
RUNS = {"not slow and not timing": "default", "slow and not timing": "slow"}
COLS = ("run", "file", "reason", "count", "kind")
MACHINE = re.compile(r"not on this host|PRICED_GRAMMARS|absent|not installed|could not import|not present")


def read():
    if not os.path.exists(TABLE):
        return {}
    with open(TABLE, encoding="utf-8") as fh:
        rows = [ln.rstrip("\n").split("\t") for ln in fh if ln.strip() and not ln.startswith("#")][1:]
    return {(r[0], r[1], r[2]): (int(r[3]), r[4]) for r in rows}


def measured(reports):
    out = collections.Counter()
    for rep in reports:
        if hasattr(rep, "wasxfail"):
            continue
        why = rep.longrepr[2] if isinstance(rep.longrepr, tuple) else str(rep.longrepr)
        why = re.sub(r"(?:/[^\s/]+){2,}", "<path>", why.replace("Skipped: ", "", 1))
        out[rep.nodeid.split("::")[0].split("tests/")[-1], re.sub(r"\d+", "#", " ".join(why.split()))] += 1
    return out


def rows_of(table, run):
    """{(file, reason): (count, kind)} of one run; with no run named, of both together."""
    out = {}
    for (name, f, why), (n, kind) in table.items():
        if run in (None, name):
            out[f, why] = (n + out.get((f, why), (0,))[0], kind)
    return out


def compare(got, table, whole):
    bad = []
    for k in sorted(set(got) | set(table)):
        n, (want, kind) = got.get(k, 0), table.get(k, (0, ""))
        if n > want:
            bad.append(f"{k[0]}: {n} skip, the table says {want}: {k[1]}")
        elif whole and n < want and not (kind == "machine" and n == 0):
            bad.append(f"{k[0]}: only {n} skip, the table says {want}: {k[1]}")
    return bad


def pytest_addoption(parser):
    parser.addoption("--skips-write", action="store_true", help="write tests/skips.tsv again, after the new reasons were read")


def pytest_sessionfinish(session, exitstatus):
    cfg = session.config
    tr = cfg.pluginmanager.get_plugin("terminalreporter")
    if tr is None or hasattr(cfg, "workerinput") or cfg.option.collectonly:
        return
    o = cfg.option
    run = RUNS.get(o.markexpr)
    whole = run is not None and exitstatus in (0, 1) and not (
        o.keyword or getattr(o, "lf", False) or o.maxfail or o.ignore or o.ignore_glob or o.deselect
        or any(os.path.realpath(os.path.join(str(cfg.invocation_params.dir), a)) not in (HERE, os.path.dirname(HERE)) for a in cfg.args))
    got, table = measured(tr.stats.get("skipped", ())), read()
    if o.skips_write and whole:
        mine = rows_of(table, run)
        new = {k: v for k, v in table.items() if k[0] != run}
        for k in set(got) | {k for k, v in mine.items() if v[1] == "machine"}:
            n, (want, kind) = got.get(k, 0), mine.get(k, (0, ""))
            new[(run, *k)] = (n or want, kind or ("machine" if MACHINE.search(k[1]) else "shape"))
        with open(TABLE, "w", encoding="utf-8") as fh:
            fh.write("# which tests skip, and why that is right; see skips.py\n" + "\t".join(COLS) + "\n")
            for k in sorted(new):
                fh.write("\t".join((*k, *map(str, new[k]))) + "\n")
        table = read()
    table = rows_of(table, run)
    bad = compare(got, table, whole)
    off = sum(n for k, n in got.items() if table.get(k, (0, ""))[1] == "machine")
    cfg.stash_skips = [f"skipped: {sum(got.values())} tests, {off} of them because something is not on this machine; "
                       f"{len(bad)} reason(s) not as in tests/skips.tsv"] + ["  " + b for b in bad]
    if bad and session.exitstatus == 0:
        session.exitstatus = 1


def pytest_terminal_summary(terminalreporter, config):
    for ln in getattr(config, "stash_skips", ()):
        terminalreporter.write_line(ln)
