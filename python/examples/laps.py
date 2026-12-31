"""Laps on its own terms: runs beside the claims of V.37–V.44 (tables of runs, not claims).

A quick look, under a minute: `python examples/laps.py --upto 70 --draw-upto 70`. The defaults are a long measurement: one
grammar at one base takes minutes up to the count 20,000, and the whole battery up to a million many times that. Name a
GRAMMAR, or lower `--upto` and `--draw-upto`, for a shorter one.

Run with `python examples/laps.py [GRAMMAR …] [--budget 0.01] [--bases diversity,unit] [--upto 1000000]
[--draw-upto 20000] [--node-budget 20000000] [--node-cap N] [--step-cap 64] [--head-cap 4096] [--walk-cap 16777216]
[--out DIR] [--tag TAG] [--extras]`. A GRAMMAR is a JSON file or a name of the battery below (default: the whole
battery). For every grammar and base it runs `Laps` at the budget, computes every stage ending at or before
`--upto`, draws the counts `1 … --draw-upto` with one integer seed (stopping early once `--node-budget` nodes are
drawn) and writes one CSV row per stage: the counts; distinct derivations per draw and per node so far; nodes per new
derivation over the stage; the ranges (`rule:L+w` per component moved from the base) and the switch; the certified
head-exact reading's bracket and the collision reading at the same law against the budget; `met` and `held`; the
cumulative head's size, completeness and mass; the expected nodes per draw against the node cap; the search's
steps, head walks, candidate readings and skipped candidates; the stage's compute, head and draw seconds; peak memory
(empty on Windows, which does not report it).

`--cost` writes instead the cost-mode table (`budget=None`, `cost_mode.csv`): at ceilings of 4, 16 and 64 times the
base's expected nodes per draw, the certified repeat fraction each stage reaches. `--extras` also writes runs that
are not per stage, each beside the clause it checks: on `S → S S | a`, the expression grammar and the round witness
`A → a B | b B | x`, `B → c A | y`, the heaviest mass of the forced law
against the minimum `L` beside V.39(a)'s and V.39(a)′'s bounds `c_C f_C^L`, `c_C f_round^{⌊L/g_C⌋}` and the per-forced-stay
rate `(c_C/f_round)(f_round^{1/g_C})^L` (`ForcedLaw.forced_stay_factors`); on the no-choice components `S → a S | b`
(one exit rule) and `A → a B | x`, `B → b A | y` (two exit rules), the collision of two entries against `g_C / W_C` (V.39(c)) and, on
`S → a S | b`, the drawn forced-stay count against the draw index; on the acyclic battery grammar the reading against
the derivation count (V.42); on `S → a S | b` and `S → S S | a` the exact repeat fraction (bracketed by enumeration
to a mass floor) beside the head-exact and the collision readings at the fixed setting of the first six stages
(V.38, V.41: exact ≤ head-exact ≤ collision).

The extras stop at the count `--upto` too. Tables go to `OUT` (default `examples/out/laps/`) as `<grammar>.csv`, and
the extras as `extras_*.csv`.
"""

from __future__ import annotations

import argparse
import csv
import math
import pathlib
import sys
import time

try:
    import resource
except ImportError:  # Windows: the memory column stays empty
    resource = None

import numpy as np

import scfg
from scfg.bases import DiversityBase, UnitBase
from scfg.sweep.laps import ForcedLaw, HeadExactMeasure, Laps, Ranges, heavy_head_forced, unite

BASES = {"diversity": DiversityBase, "unit": UnitBase}
BATTERY = {
    "acyclic": 'S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"',
    "right_linear": 'S -> "a" S | "b"',
    "branching": 'S -> S S | "a"',
    "two_stays": 'S -> "a" S | "b" S | "c"',
    "mutual": 'A -> "a" B | "x"\nB -> "b" A | A A | "y"',
    "mutual_linear": 'A -> "a" B | "x"\nB -> "b" A | "y"',
    "component_free_option": 'S -> "a" | T\nT -> "x" T | "y"',
    "chain": 'S -> "s" S | T\nT -> T T | "(" T ")" | D\nD -> "0" | "1"',
    "lower_component": 'S -> A\nA -> "a" A | B\nB -> D\nD -> "d" D | "e"',
}
FIELDS = ["grammar", "base", "budget", "stage", "first", "last", "drawn", "distinct", "nodes", "distinct_per_draw",
          "distinct_per_node", "nodes_per_new", "ranges", "switch", "reading_lower", "reading_upper",
          "collision_reading", "met", "held", "head_size", "head_complete", "head_mass", "expected_nodes",
          "node_cap", "steps", "path", "walks", "candidates", "skipped", "capped", "stage_seconds", "head_seconds",
          "draw_seconds", "peak_mb", "note"]


def load(name: str):
    if name in BATTERY:
        return name, scfg.Grammar.from_text(BATTERY[name])
    return pathlib.Path(name).stem, scfg.Grammar.load(name)


def peak_mb() -> float | str:
    """The peak memory of this process in MiB; empty where the system does not say."""
    if resource is None:
        return ""
    unit = 1024.0 ** 2 if sys.platform == "darwin" else 1024.0  # bytes on macOS, KiB elsewhere
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / unit, 1)


def run(name, g, base_name, a, writer, out) -> None:
    sw = Laps(g, budget=a.budget, base=BASES[base_name](), node_cap=a.node_cap, step_cap=a.step_cap,
                     head_cap=a.head_cap, walk_cap=a.walk_cap)
    seen: set = set()
    drawn = nodes = 0
    j = 0
    while sw.clock.end(j) <= a.upto:
        t0 = time.perf_counter()
        st = sw.stage(sw.clock.end(j))
        compute = time.perf_counter() - t0
        t1 = time.perf_counter()
        stage_nodes = stage_new = 0
        for c in range(st.first, min(st.last, a.draw_upto) + 1):
            if nodes >= a.node_budget:
                break
            d = sw.draw(c, seed=a.seed)
            size = d.size
            nodes += size
            stage_nodes += size
            drawn += 1
            if d not in seen:
                seen.add(d)
                stage_new += 1
        draw_secs = time.perf_counter() - t1
        rng = " ".join(f"{k[0]}:{L}+{w}" for k, (L, w) in st.ranges.items() if (L, w) != (0, 1))
        row = dict(grammar=name, base=base_name, budget=a.budget, stage=st.index, first=st.first, last=st.last,
                   drawn=drawn, distinct=len(seen), nodes=nodes,
                   distinct_per_draw=len(seen) / drawn if drawn else "",
                   distinct_per_node=len(seen) / nodes if nodes else "",
                   nodes_per_new=stage_nodes / stage_new if stage_new else "", ranges=rng, switch=st.switch,
                   reading_lower=st.reading.lower, reading_upper=st.reading.upper,
                   collision_reading=st.collision_reading.upper, met=st.met, held=st.held, head_size=st.head_size,
                   head_complete=st.head_complete, head_mass=st.head_mass, expected_nodes=st.expected_nodes,
                   node_cap=a.node_cap or "", steps=st.steps, path=" ".join(st.path[-6:]), walks=st.walks,
                   candidates=st.candidates, skipped=st.skipped, capped=st.capped, stage_seconds=round(compute, 4),
                   head_seconds=round(st.head_seconds, 4),
                   draw_seconds=round(draw_secs, 4), peak_mb=peak_mb(), note=st.note)
        writer.writerow(row)
        out.flush()
        print(f"{name:16s} {base_name:9s} j={st.index:2d} N={st.last:8d} {rng:24s} sw={st.switch!s:5s} "
              f"rep<={st.reading.upper:.4g} coll={st.collision_reading.upper:.4g} met={st.met!s:5s} "
              f"held={st.held!s:5s} nodes/draw={st.expected_nodes:.4g} steps={st.steps:2d} walks={st.walks:2d} "
              f"head={st.head_size}"
              f"{'' if st.head_complete else '+'} {compute:.2f}s", flush=True)
        j += 1


def exact_bracket(sw, j, floor=1e-5, cap=20_000, walk_cap=1 << 20):
    """The exact repeat fraction at stage `j`'s end, bracketed: below, `Σ rep_τ / N` over the derivations enumerated
    above `floor` under every stage law; above, the head-exact reading at that set united with the stage's head."""
    sts = [sw.stage(sw.clock.end(i)) for i in range(j + 1)]
    N, laws = sts[-1].last, [st.law for st in sts]
    n = np.array([st.draws for st in sts], dtype=float)
    head = sts[-1].head
    for law in laws:
        head = unite(head, heavy_head_forced(law, floor, cap, walk_cap), laws[-1])
    a = np.column_stack([np.exp(law.log_masses(head.derivations)) for law in laws])
    rep = a @ n - 1 + np.prod((1 - a) ** n, axis=1)
    lower = float(np.clip(rep, 0, None).sum()) / N
    history = tuple((law, int(m)) for law, m in zip(laws[:-1], n[:-1]))
    upper = HeadExactMeasure(N, int(n[-1]), history).reading(laws[-1], head).upper
    return lower, upper, len(head)


def chain_exact(sw, j, eps=1e-18):
    """On `S → a S | b` a derivation is its number `t` of `a`s, and a forced law's mass of it is
    `(1/w) Σ_{L ≤ r ≤ min(t, L+w−1)} P(a)^{t−r} P(b)` (`r` forced stays, then the caller's overrun): the exact repeat
    fraction at stage `j`'s end, summed over `t` until every law's remaining mass is below `eps` (the rest bounded by
    its pairs and added to the upper end)."""
    sts = [sw.stage(sw.clock.end(i)) for i in range(j + 1)]
    pa, pb = sw.base.probability("S", 0), sw.base.probability("S", 1)
    tops = [L + wd - 1 for L, wd in (st.ranges[("S",)] for st in sts)]
    T = max(tops) + int(math.ceil(math.log(eps) / math.log(pa))) + 1
    t = np.arange(T + 1)
    cols = []
    for st in sts:
        L, wd = st.ranges[("S",)]
        r_hi = np.minimum(t, L + wd - 1)
        cnt = np.maximum(r_hi - L + 1, 0)
        # Σ_{r=L}^{r_hi} pa^{t−r} = pa^{t−r_hi} (1 − pa^cnt) / (1 − pa)
        mass = np.where(cnt > 0, pa ** (t - r_hi) * (1 - pa ** cnt) / (1 - pa) * pb / wd, 0.0)
        cols.append(mass)
    a = np.column_stack(cols)
    n = np.array([st.draws for st in sts], dtype=float)
    N = sts[-1].last
    rep = a @ n - 1 + np.prod((1 - a) ** n, axis=1)
    lower = float(np.clip(rep, 0, None).sum()) / N
    left = np.clip(1 - a.sum(axis=0), 0, None)  # the mass past T under each law
    pairs_left = float((n @ left) ** 2) / 2
    return lower, lower + pairs_left / N, T + 1


def extras(out_dir: pathlib.Path, a) -> None:
    """The runs that are not per stage, beside the clauses they check (V.39(a)-(c), V.42; V.38/V.41 for the exact
    repeat fraction below both readings)."""
    root = pathlib.Path(__file__).resolve().parent.parent
    expr = scfg.Grammar.load(str(root / "grammars" / "expr.json"))
    with open(out_dir / "extras_exact.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["grammar", "base", "stage", "N", "ranges", "exact_lower", "exact_upper", "head_exact_upper",
                    "collision_upper", "met", "enumerated", "seconds"])
        for name in ("right_linear", "branching"):
            sw = Laps(scfg.Grammar.from_text(BATTERY[name]), budget=a.budget, walk_cap=a.walk_cap)
            for j in range(6):
                if sw.clock.end(j) > a.upto:
                    break
                t0 = time.perf_counter()
                st = sw.stage(sw.clock.end(j))
                lo, hi, size = chain_exact(sw, j) if name == "right_linear" else exact_bracket(sw, j)
                row = [name, "diversity", j, st.last, " ".join(f"{L}+{wd}" for L, wd in st.ranges.values()), lo, hi,
                       st.reading.upper, st.collision_reading.upper, st.met, size, round(time.perf_counter() - t0, 3)]
                w.writerow(row)
                print("exact", *row, flush=True)
    with open(out_dir / "extras_heaviest.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["grammar", "base", "L", "w", "heaviest_mass", "bound_W", "c_f_pow_L", "c_round_pow", "per_forced_stay",
                    "expected_nodes", "collision_probability", "seconds"])
        rounds = scfg.Grammar.from_text('A -> "a" B | "b" B | "x"\nB -> "c" A | "y"')
        for name, g in (("branching", scfg.Grammar.from_text(BATTERY["branching"])), ("expr", expr),
                        ("rounds", rounds)):
            for base_name, B in BASES.items():
                q = B().build(g)
                for L in range(13):
                    t0 = time.perf_counter()
                    k = len(law_cyclic(q))
                    law = ForcedLaw(q, Ranges((L,) * k, (1,) * k))
                    head = heavy_head_forced(law, 0.0, 256)  # the first listed is the heaviest
                    rf = list(law.forced_stay_factors().values())[0] if k == 1 else None  # V.39 forces one component
                    bounds = ([rf.geometric_bound(L), rf.round_bound(L), rf.forced_stay_bound(L) if rf.f_round > 0 else ""]
                              if rf else ["", "", ""])
                    row = [name, base_name, L, 1, float(head.masses[0]) if len(head) else "",
                           float(np.exp(law.start_bound())), *bounds, law.expected_size(), law.collision(law).value,
                           round(time.perf_counter() - t0, 4)]
                    w.writerow(row)
                    print("heaviest", *row, flush=True)
    with open(out_dir / "extras_no_choice.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["grammar", "base", "L", "w", "g_C", "collision_two_entries", "g_over_w", "draw_index",
                    "forced_stays"])
        for name, t, g_c in (("right_linear", BATTERY["right_linear"], 1),
                             ("residues_one_exit_rule", 'A -> "a" B | "x"\nB -> "b" A', 1),
                             ("residues_two_exit_rules", BATTERY["mutual_linear"], 2)):
            g = scfg.Grammar.from_text(t)
            for base_name, B in BASES.items():
                q = B().build(g)
                for L, wid in ((0, 1), (0, 4), (3, 16), (0, 256), (10, 4096), (0, 2 ** 20)):
                    law = ForcedLaw(q, Ranges((L,), (wid,)))
                    w.writerow([name, base_name, L, wid, g_c, law.collision(law).value, g_c / wid, "", ""])
        sw = Laps(scfg.Grammar.from_text(BATTERY["right_linear"]), budget=a.budget, walk_cap=a.walk_cap)
        for c in list(range(1, 200)) + list(range(200, 2000, 37)):
            if c > a.upto:
                break
            st = sw.stage(c)
            d = st.law.draw(np.random.default_rng([7, c]))
            w.writerow(["right_linear", "diversity", *st.ranges[("S",)], 1, "", "", c, d.size - 1])
    with open(out_dir / "extras_acyclic.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["grammar", "base", "budget", "derivations", "N", "reading_upper", "collision_reading", "met",
                    "note"])
        for base_name, B in BASES.items():
            sw = Laps(scfg.Grammar.from_text(BATTERY["acyclic"]), budget=a.budget, base=B())
            for j in range(10):
                if sw.clock.end(j) > a.upto:
                    break
                st = sw.stage(sw.clock.end(j))
                w.writerow(["acyclic", base_name, a.budget, 7, st.last, st.reading.upper, st.collision_reading.upper,
                            st.met, st.note])


def cost_table(out_dir: pathlib.Path, a) -> None:
    """The cost mode (`budget=None`): at ceilings of 4, 16 and 64 times the base's expected nodes per draw, the
    certified repeat fraction each stage reaches, its ranges, nodes, steps and seconds."""
    with open(out_dir / "cost_mode.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["grammar", "base", "ceiling_x", "node_cap", "stage", "N", "ranges", "switch", "reading_upper",
                    "collision_upper", "expected_nodes", "steps", "walks", "candidates", "capped", "stage_seconds"])
        specs = list(a.grammars) or ["branching", "two_stays", "right_linear", "grammars/expr.json"]
        for spec in specs:
            name, g = load(spec)
            for base_name in a.bases.split(","):
                q = BASES[base_name.strip()]().build(g)
                for x in (4, 16, 64):
                    cap = x * q.expected_size()
                    sw = Laps(q, budget=None, node_cap=cap, step_cap=a.step_cap, head_cap=a.head_cap,
                                     walk_cap=a.walk_cap)
                    j = 0
                    while sw.clock.end(j) <= a.upto:
                        t0 = time.perf_counter()
                        st = sw.stage(sw.clock.end(j))
                        rng = " ".join(f"{k[0]}:{L}+{wd}" for k, (L, wd) in st.ranges.items() if (L, wd) != (0, 1))
                        row = [name, base_name, x, cap, j, st.last, rng, st.switch, st.reading.upper,
                               st.collision_reading.upper, st.expected_nodes, st.steps, st.walks, st.candidates,
                               st.capped, round(time.perf_counter() - t0, 4)]
                        w.writerow(row)
                        f.flush()
                        print("cost", *row, flush=True)
                        j += 1


def law_cyclic(q) -> list:
    return [c for c in q.grammar.condensation if c.cyclic]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("grammars", nargs="*", metavar="GRAMMAR",
                    help=f"JSON files or names of the battery (default: all of it): {', '.join(BATTERY)}")
    ap.add_argument("--budget", type=float, default=0.01, help="the repeat budget (default %(default)s)")
    ap.add_argument("--bases", default="diversity,unit", help="comma-separated: diversity, unit (default: both)")
    ap.add_argument("--upto", type=int, default=1_000_000,
                    help="compute the stages that end at or before this count (default %(default)s)")
    ap.add_argument("--draw-upto", type=int, default=20_000, help="draw the counts up to this one (default %(default)s)")
    ap.add_argument("--node-budget", type=int, default=20_000_000,
                    help="stop drawing once this many nodes are drawn (default %(default)s)")
    ap.add_argument("--node-cap", type=float, default=None, help="Laps' cap on the expected nodes per draw")
    ap.add_argument("--step-cap", type=int, default=64, help="Laps' cap on search steps per stage (default %(default)s)")
    ap.add_argument("--head-cap", type=int, default=4096, help="Laps' cap on the head's size (default %(default)s)")
    ap.add_argument("--walk-cap", type=int, default=1 << 24, help="Laps' cap on a head walk (default %(default)s)")
    ap.add_argument("--seed", type=int, default=7, help="the seed of the draws (default %(default)s)")
    ap.add_argument("--tag", default="", help="a suffix for the names of the tables")
    ap.add_argument("--out", default=None, help="the folder of the tables (default examples/out/laps)")
    ap.add_argument("--extras", action="store_true", help="also write the tables that are not per stage")
    ap.add_argument("--cost", action="store_true", help="the cost-mode table (budget=None) at 4x, 16x, 64x the base's "
                                                         "expected nodes per draw, on GRAMMAR … (default: four battery "
                                                         "grammars)")
    a = ap.parse_args()
    root = pathlib.Path(__file__).resolve().parent.parent
    out_dir = pathlib.Path(a.out) if a.out else root / "examples" / "out" / "laps"
    out_dir.mkdir(parents=True, exist_ok=True)
    if a.cost:
        cost_table(out_dir, a)
        return
    if a.extras:
        extras(out_dir, a)
    for spec in a.grammars or ([] if a.extras else list(BATTERY)):
        name, g = load(spec)
        path = out_dir / f"{name}{a.tag}.csv"
        with open(path, "w", newline="") as out:
            writer = csv.DictWriter(out, FIELDS)
            writer.writeheader()
            for base_name in a.bases.split(","):
                run(name, g, base_name.strip(), a, writer, out)
        print(f"wrote {path}")


if __name__ == "__main__":
    main()
