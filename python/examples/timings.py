"""The timing tables of `docs/SCALE.md`, measured again and printed as Markdown.

Run with `python examples/timings.py [TABLE …] [--grammars c,java] [--limit 600]`. A TABLE is `operations`, `slow`,
`sweep` or `sentences` (default: all four, about an hour on one core; `python examples/timings.py sentences` takes a minute).
Every row is measured in a fresh process with one math thread, so that no row profits from what another has cached; the
memory is the peak of that process, and is left empty where the system does not report it (Windows). An operation past
`--limit` seconds is stopped and printed as `>600`.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import statistics
import subprocess
import sys
import time

try:
    import resource
except ImportError:  # Windows: no peak memory
    resource = None

import scfg
from scfg import measure
from scfg.bases import DiversityBase, FlatBase, UnitBase

REAL = pathlib.Path(__file__).resolve().parents[1] / "grammars" / "real"
GRAMMARS = {"c": "C", "java": "Java", "python": "Python 3.14", "plsql": "PL/SQL"}
SYNTHETIC = {"1000": "synthetic", "10000": "synthetic"}
BASES = ("unit", "flat", "Diversity", "imported")
SLOW = {
    "discovery_exponent": lambda p: p.discovery_exponent(),
    "pressure(p, 1)": lambda p: measure.pressure(p, 1.0),
    "pressure(p, 0)": lambda p: measure.pressure(p, 0.0),
    "uniform_node_label_law": lambda p: measure.uniform_node_label_law(p),
    "equipartition_interval": lambda p: measure.equipartition_interval(p),
    "max_entropy": lambda p: measure.max_entropy(p.grammar, 0.9 * p.solved_charge[p.grammar.start]),
}
SENTENCES = {
    "expressions (3 rules)": ('expr -> expr "+" term | term\nterm -> term "*" factor | factor\nfactor -> "x" | "(" expr ")"',
                              lambda n: ["x"] + ["+", "x"] * (n // 2)),
    "ambiguous sums (1 rule)": ('E -> E "+" E | "x"', lambda n: ["x"] + ["+", "x"] * (n // 2)),
    "a small English (8 rules)": ('S -> NP VP\nNP -> Det N | NP PP | "she"\nVP -> V NP | VP PP | V\nPP -> P NP\n'
                                  'Det -> "the" | "a"\nN -> "dog" | "man" | "telescope"\nV -> "saw" | "ran"\nP -> "with"',
                                  lambda n: ["she", "saw"] + ["with", "the", "dog"] * (n // 3)),
    "a statement of Java (314 rules)": ("java.json", lambda n: ["return", "this"] + ["+", "this"] * ((n - 2) // 2) + [";"]),
}
LENGTHS = (5, 11, 20, 41)


def clock(f):
    """What `f()` returns, and its seconds."""
    t = time.perf_counter()
    value = f()
    return value, time.perf_counter() - t


def seconds(t: float) -> str:
    return "<0.01" if t < 0.01 else f"{t:.2g}" if t < 10 else f"{t:.0f}"


def milliseconds(t: float) -> str:
    return f"{t:.1f} s" if t >= 1 else f"{1e3 * t:.2g} ms" if t < 0.01 else f"{1e3 * t:.0f} ms"


def peak() -> str:
    """The peak memory of this process, or nothing where the system does not say."""
    if resource is None:
        return ""
    unit = 2 ** 20 if sys.platform == "darwin" else 2 ** 10  # bytes on macOS, KiB elsewhere
    return f"{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / unit:.0f} MiB"


def load(name: str):
    if name in SYNTHETIC:
        from scale_check import synthetic  # the generator of the size ladder, beside this script
        return synthetic(int(name))
    return scfg.Grammar.load(REAL / f"{name}.json")


def flat_recipe(g):
    """The flat base, or where it is refused (C, Java) the flat law at the largest parameter the refusal names."""
    try:
        scfg.flat.unit_parameter(g)
        return FlatBase()
    except scfg.Unrepresentable as err:
        return FlatBase(err.parameter)


# -- the rows: each function runs in a process of its own and returns the cells of one row ----------------------


def operations(name: str) -> list[str]:
    g, t_load = clock(lambda: load(name))
    p, t_price = clock(g.price)
    cells = [f"{len(g.rules):,}", f"{len(g.productions):,}", seconds(t_load), seconds(t_price),
             seconds(clock(lambda: p.sample(1000, seed=1))[1]), seconds(clock(p.entropy)[1])]
    try:
        cells.append(seconds(clock(lambda: p.mask(g.productions[-1].key).undo())[1]))
    except (scfg.Refused, scfg.NotProductive):  # on Java the last production is the only way for its rule to finish
        cells.append("refused")
    cells.append("(see below)" if name in SYNTHETIC else
                 seconds(clock(lambda: scfg.enumerate(p, 0, 20, order="probability"))[1]))
    recipe = flat_recipe(g)
    cells.append(seconds(clock(lambda: recipe.build(g))[1]))
    sw = scfg.Sweep(g)
    return [*cells, seconds(clock(lambda: sw.stage(100))[1]), peak()]


def slow(name: str, reading: str) -> list[str]:
    p = load(name).price()
    start = time.perf_counter()
    try:
        SLOW[reading](p)
    except scfg.ScfgError:
        return [f"{seconds(time.perf_counter() - start)} (refused)"]
    return [seconds(time.perf_counter() - start)]


def sweep(name: str, base: str) -> list[str]:
    g = load(name)
    if base == "imported":  # the unit base's law brought back at the step charge
        def build():
            return scfg.Sweep(g.import_probabilities(g.unit_base().probabilities.array))
    else:
        recipe = {"unit": lambda g: UnitBase(), "Diversity": lambda g: DiversityBase(), "flat": flat_recipe}[base]

        def build():
            return scfg.Sweep(g, base=recipe(g))
    sw, t_built = clock(build)
    stages, draws, frontiers = [], [], []
    for count in (100, 1000):
        st, t = clock(lambda count=count: sw.stage(count))
        stages.append(seconds(t))
        frontiers.append(str(st.frontier))
        batch, t = clock(lambda count=count: [sw.draw(count + i, seed=1) for i in range(20)])
        draws.append(milliseconds(t / 20))
    median = statistics.median(d.size for d in batch)
    return [seconds(t_built), *stages, *draws, " / ".join(frontiers), f"{median:,.0f}", peak()]


def sentences(name: str, length: str) -> list[str]:
    source, sentence = SENTENCES[name]
    p = (scfg.Grammar.from_text(source) if "->" in source else scfg.Grammar.load(REAL / source, start="statement")).price()
    scfg.sentence_counts([sentence(LENGTHS[0])])(p)  # the first call loads what the others share

    def once():
        return clock(lambda: scfg.sentence_counts([sentence(int(length))])(p))[1]

    first = once()
    return [milliseconds(min([first, *(once() for _ in range(4 if first < 1 else 0))]))]


# -- the tables ---------------------------------------------------------------------------------------------------


def child(limit: float, *args: str) -> list[str] | None:
    """The cells of one row, measured in a fresh process; None past the limit."""
    env = {**os.environ, "OPENBLAS_NUM_THREADS": "1"}
    try:
        run = subprocess.run([sys.executable, __file__, "--row", *args], capture_output=True, text=True, env=env,
                             timeout=limit)
    except subprocess.TimeoutExpired:
        return None
    if run.returncode:
        sys.exit(run.stderr)
    return run.stdout.rstrip("\n").split("\t")


def line(cells) -> None:
    print("| " + " | ".join(cells) + " |", flush=True)


def header(*names: str) -> None:
    print()
    line(names)
    print("|" + "---|" * len(names))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("tables", nargs="*", metavar="TABLE", help="operations, slow, sweep, sentences (default: all)")
    ap.add_argument("--grammars", default=",".join(GRAMMARS), help="which real grammars (default %(default)s)")
    ap.add_argument("--no-synthetic", action="store_true", help="leave the two synthetic grammars out of `operations`")
    ap.add_argument("--limit", type=float, default=600.0, help="seconds per row (default %(default)s)")
    ap.add_argument("--row", nargs="+", help=argparse.SUPPRESS)
    a = ap.parse_args()
    if a.row:
        rows = {"operations": operations, "slow": slow, "sweep": sweep, "sentences": sentences}
        print("\t".join(rows[a.row[0]](*a.row[1:])))
        return
    unknown = set(a.tables) - {"operations", "slow", "sweep", "sentences"}
    if unknown:
        ap.error(f"no table {sorted(unknown)[0]!r}")
    tables, over = a.tables or ["operations", "slow", "sweep", "sentences"], f">{a.limit:.0f}"
    names = [n for n in a.grammars.split(",") if n]
    if "operations" in tables:
        header("grammar", "rules", "productions", "load", "price", "sample 1000", "entropy", "mask + undo",
               "20 most probable", "flat base", "stages to count 100", "peak memory")
        for n in names + ([] if a.no_synthetic else list(SYNTHETIC)):
            line([{**GRAMMARS, **SYNTHETIC}[n], *(child(a.limit, "operations", n) or [over])])
    if "slow" in tables:
        header("grammar", *(f"`{reading}`" for reading in SLOW))
        for n in names:
            line([GRAMMARS[n], *((child(a.limit, "slow", n, reading) or [over])[0] for reading in SLOW)])
    if "sweep" in tables:
        header("grammar", "base", "sweep built", "stages to 100", "to 1,000", "draw at 100", "draw at 1,000",
               "`𝒥` at 100 / 1,000", "median size at 1,000", "peak memory")
        for n in names:
            for base in BASES:
                line([GRAMMARS[n], base, *(child(a.limit, "sweep", n, base) or [over])])
    if "sentences" in tables:
        header("grammar", *(f"{n} tokens" for n in LENGTHS))
        for name in SENTENCES:
            line([name, *((child(a.limit, "sentences", name, str(n)) or [over])[0] for n in LENGTHS)])


if __name__ == "__main__":
    main()
