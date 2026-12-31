"""Scale check (a diagnosis harness, not a test): how every public operation grows with the grammar.

A quick look, about half a minute: `python examples/scale_check.py 250,500,1000 --no-real --only load`. Every operation at
100 rules takes a minute or two, the bundled real grammars several minutes more, and the default ladder to 10,000 rules hours.

Run with `python examples/scale_check.py [sizes] [--memory GiB] [--op-timeout s] [--only a,b] [--skip a,b] [--json f]`,
e.g. `python examples/scale_check.py 250,500,1000,2000,4000,10000 --memory 24`. For every size on the
ladder it builds a synthetic grammar of that many rules and, in a fresh child process limited to
`--memory` GiB of address space (`RLIMIT_AS`, so a blow-up is a `MemoryError`, never a machine
brought down), times each operation and records the peak resident memory the operation itself added
(`VmHWM` reset before it through `/proc/self/clear_refs`). What an operation reads (the pricing, a
second pricing, a sample, a fit) is computed before its clock starts. The real grammars in
`grammars/` are checked once at the start.

The operations cover every public family: load and gate, price and certificate, IMPORT, sampling,
the bases (flat, unit) and the Diversity pricing,
every measurement of `scfg.measure`, every move, the estimators, EM and the certified decision, the
targets, every structure change and its undo, enumeration in both orders, and the sweep's first
stage. `--only` and `--skip` (comma-separated operation names or families such as `structure`)
restrict the run.

Then, per operation, it fits the growth exponent `k` of time and of memory against the number of
rules (`t ∝ n^k`, least squares in logs over the sizes where it ran and took over 10 ms / 10 MB) and,
from the three largest sizes, the TAIL exponent; it FLAGS an operation whose tail time exponent
exceeds `n^1.5`, whose memory grows faster than `n^1.3`, or that failed (a timeout, a `MemoryError`,
an unexpected exception — a `Refused` with its numbers is an answer, not a failure). The grammars
here have productions ∝ rules, so the honest cost of a pass is about linear: a whole-grammar dense
`n × n` array or an `n³` solve shows up as `k ≈ 2` or `3`. Each operation's time is also shown
relative to pricing at the same size. For each flagged operation it re-runs the largest size it
completed under cProfile and prints the top ten functions by cumulative time.

The synthetic grammar mixes the shapes that matter: a long chain of components bottom-up — mostly
one to four rules, some large (up to `n/25` rules) — each acyclic, a linear cycle or a branching
cycle; every exit references 2 to 5 rules below, every stay references its own component (once in a
linear one, 2–3 times in a branching one) and 1–2 rules below; the start references every component,
so every rule is reachable and productive.

The children run with `OPENBLAS_NUM_THREADS=1` unless the variable is already set (a multithreaded
OpenBLAS on a loaded many-core machine can be a thousand times slower on a small dense solve).

Written for Linux. On macOS the memory column stays zero, since it is read from `/proc`; on Windows neither `--memory` nor
the two limits on an operation's time are enforced either.
"""

from __future__ import annotations

import argparse
import cProfile
import io
import json
import os
import pathlib
import pstats
import signal
import subprocess
import sys
import time

try:
    import resource
except ImportError:  # Windows: no memory limit
    resource = None

import numpy as np

HERE = pathlib.Path(__file__).resolve()
GRAMMARS = HERE.parent.parent / "grammars"
TIME_EXPONENT, MEMORY_EXPONENT = 1.5, 1.3


# -- the synthetic grammar ------------------------------------------------------------------------


def synthetic(rules: int, seed: int = 0):
    """A `rules`-rule grammar: a chain of acyclic, linear and branching components (see the module doc)."""
    import scfg

    rng = np.random.default_rng(seed)
    names = [f"r{k}" for k in range(rules)]
    components: list[list[str]] = []
    k = 0
    while k < rules:
        large = rng.random() < 0.05 and rules >= 100
        size = int(rng.integers(5, max(6, rules // 25) + 1)) if large else int(rng.integers(1, 5))
        components.append(names[k:k + min(size, rules - k)])
        k += size
    body: dict[str, list] = {}
    for c, comp in enumerate(components):
        below = [r for prev in components[max(0, c - 40):c] for r in prev]  # a long chain: nearby below
        kind = "acyclic" if len(comp) == 1 and (c == 0 or rng.random() < 0.3) else \
            str(rng.choice(["linear", "branching"]))
        for i, r in enumerate(comp):
            alts = []
            for _ in range(int(rng.integers(2, 5))):  # exits: tokens and rules below only
                refs = list(rng.choice(below, size=int(rng.integers(2, 6)))) if below else []
                alts.append([f"t{len(alts)}"] + [scfg.Ref(s) for s in refs])
            if kind != "acyclic":
                for _ in range(int(rng.integers(1, 3))):  # stays: into the component, and below
                    inside = 1 if kind == "linear" else int(rng.integers(2, 4))
                    refs = list(rng.choice(comp, size=inside))
                    refs += list(rng.choice(below, size=int(rng.integers(1, 3)))) if below else []
                    alts.append(["s"] + [scfg.Ref(s) for s in refs])
                if len(comp) > 1:  # the cycle through every rule of the component
                    alts.append(["c", scfg.Ref(comp[(i + 1) % len(comp)])])
            body[r] = alts
    top = {"start": [["u", scfg.Ref(comp[0])] for comp in components]}
    return scfg.Grammar({**top, **body}, start="start")


# -- what the operations read, computed before the clock starts --------------------------------------


class State:
    """Lazily computed inputs: `state.get("p")` computes the pricing once, and so on."""

    def __init__(self, source):
        self.source = source
        self.values: dict = {}

    def get(self, key: str):
        if key not in self.values:
            self.values[key] = getattr(self, "_" + key.replace(" ", "_"))()
        return self.values[key]

    def __getitem__(self, key: str):
        return self.get(key)

    # each input, from the ones before it
    def _g(self):
        return self.source()

    def _p(self):
        return self["g"].price()

    def _q(self):  # a second pricing on the same skeleton: shares away from equal
        g = self["g"]
        rng = np.random.default_rng(5)
        return g.price(shares=_rescaled(g, rng))

    def _unit(self):
        import scfg
        return self["g"].price(charge=scfg.UnitCharge())

    def _batch(self):
        return self["p"].sample(200, seed=1)

    def _counts(self):
        from scfg.estimation import counts
        return counts(self["g"], self["batch"])

    def _fit(self):
        import scfg
        return scfg.estimate(self["g"], self["batch"])

    def _visits(self):
        from scfg import measure
        return measure.production_visits(self["p"])

    def _disc(self):
        return self["p"].discovery_exponent()

    def _widest(self):  # the widest rule other than the start, and its last production
        g = self["g"]
        n = np.where(np.arange(len(g.rules)) == g.start_index, 0, g.n)
        k = int(np.argmax(n))
        return (g.rules[k], int(g.n[k]) - 1)

    def _masked(self):
        return self["p"].mask([self["widest"]])

    def _derivation(self):  # a sampled derivation with children (for a lift block)
        return next(d for d in self["batch"] if d.children)

    def _wide_production(self):  # a production with at least two references that the sample applies
        for d in self["batch"]:
            for node in d.nodes():
                if len(node.children) >= 2:
                    return node.production.key
        g = self["g"]
        return next(p.key for p in g.productions if len(p.refs) >= 2)

    def _twins(self):
        return self["p"].duplicate(self["widest"][0], "parent").priced

    def _small(self):  # a small second grammar for union and composition
        import scfg
        return scfg.Grammar.from_text('n -> "0" | "1" n').price()

    def _height(self):  # a depth bound two above the start's least height
        from scfg import graph
        g = self["g"]
        depth = graph.productivity(g.C_sparse, g.prod_rule, len(g.rules))[0]
        return int(depth[g.start_index]) + 2

    def _units(self):  # five unit productions (one reference each, into a lower component: no unit cycle)
        g = self["g"]
        comp = {r: k for k, c in enumerate(g.condensation) for r in c.rules}
        down = [p.key for p in g.productions if len(p.refs) == 1  # one reference, into a lower component
                and comp[g.rule_index(p.refs[0])] != comp[g.rule_index(p.rule)]]
        return down[:5]


def _rescaled(g, rng):
    m = rng.uniform(0.5, 1.5, len(g.productions))
    sums = np.bincount(g.prod_rule, m)
    return m * g.n[g.prod_rule] / sums[g.prod_rule]


def _operations():
    """`(family, name, uses, function(state))`: every public operation family."""
    import scfg
    from scfg import measure, moves, target
    from scfg import structure as st
    from scfg.estimation import complete_counts, counts, decide, em

    ops: list = []

    def op(family, name, *uses):
        def wrap(f):
            ops.append((family, name, uses, f))
            return f
        return wrap

    # L0: load, gate, price, certificate, IMPORT, draw
    op("load", "build + gate")(lambda s: s.source())
    op("load", "text round trip", "g")(lambda s: scfg.Grammar.from_text(s["g"].to_text()))
    op("load", "price", "g")(lambda s: s["g"].price())
    op("load", "price (unit charge)", "g")(lambda s: s["g"].price(charge=scfg.UnitCharge()))
    op("load", "with_shares", "p", "q")(lambda s: s["p"].with_shares(s["q"].shares.array))
    op("load", "recharge", "p", "widest")(lambda s: s["p"].recharge({s["widest"]: -0.5}))
    op("load", "certificate", "p")(lambda s: s["p"].certificate())
    op("load", "spectral radius", "p")(lambda s: s["p"].spectral_radius())
    op("load", "import_probabilities", "g", "q")(
        lambda s: s["g"].import_probabilities(s["q"].probabilities.array))
    op("load", "sample 200", "p")(lambda s: s["p"].sample(200, seed=1))
    op("base", "flat base", "g")(lambda s: s["g"].flat_base())
    op("base", "unit base", "g")(lambda s: s["g"].unit_base())
    op("base", "price (Diversity)", "g")(lambda s: s["g"].price(charge=scfg.DiversityCharge()))

    # L2: measurement
    op("measure", "visits", "p")(lambda s: measure.visits(s["p"]))
    op("measure", "production visits", "p")(lambda s: measure.production_visits(s["p"]))
    op("measure", "expected size", "p")(lambda s: measure.expected_size(s["p"]))
    op("measure", "charge mean", "p")(lambda s: measure.charge_mean(s["p"]))
    op("measure", "charge variance", "p")(lambda s: measure.charge_variance(s["p"]))
    op("measure", "cumulant 4", "p")(lambda s: measure.cumulant(s["p"], 4))
    op("measure", "row variance", "p")(lambda s: measure.row_variance(s["p"]))
    op("measure", "entropy", "p")(lambda s: measure.entropy(s["p"]))
    op("measure", "varentropy", "p")(lambda s: measure.varentropy(s["p"]))
    op("measure", "renyi row entropy", "p")(lambda s: measure.renyi_row_entropy(s["p"], 2.0))
    op("measure", "surprisal x200", "p", "batch")(
        lambda s: [measure.surprisal(s["p"], d) for d in s["batch"]])
    op("measure", "powered sums", "p")(lambda s: measure.powered_sums(s["p"], 2.0))
    op("measure", "renyi diversity", "p")(lambda s: measure.renyi_diversity(s["p"], 0.5))
    op("measure", "collision probability", "p")(lambda s: measure.collision_probability(s["p"]))
    op("measure", "pairs variance", "p")(lambda s: measure.coinciding_pairs_variance(s["p"], 1000))
    op("measure", "pressure", "p")(lambda s: measure.pressure(s["p"], 0.9))
    op("measure", "discovery exponent", "p")(lambda s: measure.discovery_exponent(s["p"]))
    op("measure", "divergence criterion", "p")(lambda s: measure.divergence_criterion(s["p"]))
    op("measure", "divergence", "p", "q")(lambda s: measure.divergence(s["p"], s["q"]))
    op("measure", "surprisal shift variance", "p", "q")(
        lambda s: measure.surprisal_shift_variance(s["p"], s["q"]))
    op("measure", "renyi divergence", "p", "q")(lambda s: measure.renyi_divergence(s["p"], s["q"], 0.5))
    op("measure", "divergence order", "p", "q")(lambda s: measure.divergence_order(s["p"], s["q"]))
    op("measure", "cross read", "p")(lambda s: measure.cross_read(s["p"], scfg.UnitCharge()))
    op("measure", "exchange rate", "p")(
        lambda s: measure.exchange_rate(s["p"], scfg.UnitCharge(), scfg.StepCharge()))
    op("measure", "entropy rate", "p")(lambda s: measure.entropy_rate(s["p"]))
    op("measure", "cross entropy", "p", "q")(lambda s: measure.cross_entropy(s["p"], s["q"]))
    op("measure", "infer charge", "p")(lambda s: measure.infer_charge(s["p"]))
    op("measure", "max entropy", "g", "p")(
        lambda s: measure.max_entropy(s["g"], 1.5 * s["p"].solved_charge.array[s["g"].start_index]))
    op("measure", "sibling MI", "batch", "wide_production")(
        lambda s: measure.sibling_mutual_information(s["batch"], s["wide_production"], 0, 1))

    # L3: moves
    op("moves", "mix", "p", "q")(lambda s: scfg.mix(s["p"], s["q"], 0.3))
    op("moves", "shrink", "q")(lambda s: s["q"].shrink(0.2))
    op("moves", "temper", "q")(lambda s: s["q"].temper(2.0))
    op("moves", "logits round trip", "q")(lambda s: moves.from_logits(s["q"], moves.to_logits(s["q"])))
    op("moves", "assemble", "p", "q", "widest")(
        lambda s: moves.assemble({s["widest"][0]: s["q"]}, base=s["p"]))
    op("moves", "escort", "p", "disc")(lambda s: s["p"].escort(max(1.2, 0.5 + s["disc"])))
    op("moves", "geometric mix", "p", "q")(lambda s: scfg.geometric_mix(s["p"], s["q"], 0.5))
    op("moves", "charge gradient", "q")(lambda s: moves.charge_gradient(s["q"]))
    op("moves", "shrink margin", "g")(lambda s: moves.shrink_margin(s["g"], 0.2))

    # L3: estimation
    op("estimate", "counts", "g", "batch")(lambda s: counts(s["g"], s["batch"]))
    op("estimate", "plug-in", "g", "batch")(lambda s: scfg.estimate(s["g"], s["batch"]).priced)
    op("estimate", "pooled", "g", "batch")(lambda s: scfg.estimate(s["g"], s["batch"], scfg.Pooled()).priced)
    op("estimate", "prior", "g", "batch", "p")(
        lambda s: scfg.estimate(s["g"], s["batch"], scfg.WithPrior(50, base=s["p"])).priced)
    op("estimate", "EM 3 rounds", "p", "batch")(lambda s: em(s["p"], complete_counts(s["batch"]), 3).priced)
    op("estimate", "decide", "g", "counts")(
        lambda s: decide(s["g"], s["counts"], charge=scfg.UnitCharge(), delta=0.05))

    # L3: targets
    op("target", "from expected counts", "g", "visits")(
        lambda s: target.from_expected_counts(s["g"], s["visits"].array))
    op("target", "charge targets", "g", "p")(
        lambda s: target.solved_charge_targets(s["g"], s["p"].solved_charge.array).member())
    op("target", "count conditions", "p", "widest")(
        lambda s: target.count_conditions(s["p"], [
            scfg.Expect(s["widest"]) <= 0.5 * measure.production_visits(s["p"])[s["widest"]],
            scfg.Expect.total_size() >= 1.05 * measure.expected_size(s["p"])]).priced)

    # L4: structure changes
    op("structure", "mask", "p", "widest")(lambda s: s["p"].mask([s["widest"]]).priced)
    op("structure", "unmask (undo)", "masked")(lambda s: s["masked"].undo().priced)
    op("structure", "mask law", "p", "widest")(lambda s: s["p"].mask([s["widest"]], shares=st.Law()).priced)
    op("structure", "duplicate", "p", "widest")(lambda s: s["p"].duplicate(s["widest"][0], "parent").priced)
    op("structure", "split ref", "p", "widest")(lambda s: s["p"].duplicate(s["widest"][0], "ref").priced)
    op("structure", "annotate", "p", "widest")(lambda s: s["p"].annotate({s["widest"][0]: 2}).priced)
    op("structure", "merge (coarsest)", "twins")(lambda s: s["twins"].merge().priced)
    op("structure", "coarsest", "g")(lambda s: st.coarsest(s["g"]))
    op("structure", "lift", "p", "derivation")(
        lambda s: s["p"].lift(st.Block.from_derivation(s["derivation"], depth=1)).priced)
    op("structure", "factor", "p", "wide_production")(lambda s: s["p"].factor(s["wide_production"], [0, 1]).priced)
    op("structure", "group", "p", "widest")(lambda s: s["p"].group(s["widest"][0], [0, 1]).priced)
    op("structure", "inline", "p", "wide_production")(lambda s: s["p"].inline(s["wide_production"], 0).priced)
    op("structure", "eliminate units", "p", "units")(lambda s: st.eliminate_units(s["p"], s["units"]).priced)
    op("structure", "union", "p", "small")(lambda s: scfg.union(s["p"], s["small"], mixture=[0.3, 0.7]).priced)
    op("structure", "compose", "p", "small", "widest")(
        lambda s: scfg.compose(s["p"], s["small"], s["widest"][0]).priced)
    op("structure", "product", "p")(lambda s: scfg.product(s["p"], s["p"], shares=st.Law()).priced)
    op("structure", "constrain size<=4", "p")(
        lambda s: s["p"].constrain(st.SizeWindow(1, 4), shares=st.Law()).priced)
    op("structure", "depth limit", "p", "height")(lambda s: s["p"].depth_limit(s["height"]).priced)
    op("structure", "exact depth limit", "p", "height")(lambda s: st.exact_depth_limit(s["p"], s["height"]).priced)
    op("structure", "acceptance probability", "p", "height")(
        lambda s: st.acceptance_probability(s["p"], st.HeightAutomaton(s["height"])))

    # L1: enumeration and the sweep
    op("enumerate", "canonical 20", "g")(lambda s: scfg.enumerate(s["g"], 0, 20))
    op("enumerate", "probability 20", "p")(lambda s: scfg.enumerate(s["p"], 0, 20, order="probability"))
    op("sweep", "sweep stage 1", "g")(lambda s: scfg.Sweep(s["g"], budget=0.05).stage(1))
    return ops


# -- one size, in a child process -----------------------------------------------------------------


def _vm(field: str) -> int:
    """A memory field of this process in bytes; 0 where there is no `/proc`."""
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith(field):
                    return int(line.split()[1]) * 1024
    except OSError:
        pass
    return 0


OPERATION_TIMEOUT = [600.0]  # seconds per operation (--op-timeout); past it the operation is a timeout
SWEEP_TIMEOUT = [120.0]  # seconds for the sweep's first stage (--sweep-timeout)


class OperationTimeout(Exception):
    pass


def _alarm(*_):
    raise OperationTimeout


def _set_alarm(seconds: int) -> None:
    """Raise `OperationTimeout` after `seconds` (0: call it off); nothing on Windows, which has no such signal."""
    if hasattr(signal, "SIGALRM"):
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(seconds)


def _measure(f, limit: float):
    try:
        with open("/proc/self/clear_refs", "w") as fh:
            fh.write("5")  # reset VmHWM: the peak from here is this operation's
    except OSError:
        pass
    before = _vm("VmRSS:")
    t = time.perf_counter()
    _set_alarm(max(1, int(limit)))
    status = "ok"
    try:
        value, error = f(), None
    except OperationTimeout:
        value, error, status = None, f"timeout: past {limit:.0f} s", "timeout"
    except MemoryError:
        value, error, status = None, "MemoryError", "memory"
    except Exception as err:  # a refusal (ScfgError) or a failure: recorded, the ladder goes on
        import scfg
        status = "refused" if isinstance(err, scfg.Refused) else "error"
        value, error = None, f"{type(err).__name__}: {str(err)[:200]}"
    finally:
        _set_alarm(0)
    return value, {"time": time.perf_counter() - t, "memory": max(0, _vm("VmHWM:") - before),
                   "error": error, "status": status}


def _selected(ops, only, skip=None):
    def keys(text):
        return [k.strip() for k in (text or "").split(",") if k.strip()]

    if only:
        ops = [o for o in ops if any(o[1] == k or o[0] == k for k in keys(only))]
    return [o for o in ops if not any(o[1] == k or o[0] == k for k in keys(skip))]


def child(spec: str, seed: int, profile: str | None, only: str | None, skip: str | None = None) -> None:
    """Run every operation on one grammar (`spec`: a rule count or a file) and print JSON results."""
    import scfg

    source = (lambda: synthetic(int(spec), seed)) if spec.isdigit() else (lambda: scfg.Grammar.load(spec))
    state = State(source)
    ops = _operations()
    ops = [o for o in ops if o[1] == profile] if profile else _selected(ops, only, skip)
    for family, name, uses, f in ops:
        try:
            for key in uses:
                state.get(key)
        except Exception as err:  # an input could not be computed: the operation is skipped
            print("OP", json.dumps([name, {"time": float("nan"), "memory": 0, "status": "skipped",
                                           "error": f"input failed: {type(err).__name__}: {str(err)[:120]}"}]),
                  flush=True)
            continue
        limit = SWEEP_TIMEOUT[0] if family == "sweep" else OPERATION_TIMEOUT[0]
        if profile:
            prof = cProfile.Profile()
            _set_alarm(int(limit))
            prof.enable()
            try:
                f(state)
            except BaseException:  # a timeout or a failure: the profile up to there is what is wanted
                pass
            prof.disable()
            _set_alarm(0)
            out = io.StringIO()
            pstats.Stats(prof, stream=out).sort_stats("cumulative").print_stats(12)
            print("PROFILE", json.dumps(out.getvalue()), flush=True)
            return
        print("START", json.dumps(name), flush=True)
        value, record = _measure(lambda: f(state), limit)
        print("OP", json.dumps([name, record]), flush=True)
        if name == "build + gate" and value is not None:
            shape = {"rules": len(value.rules), "productions": len(value.productions),
                     "components": len(value.condensation),
                     "largest component": max(len(c.rules) for c in value.condensation)}
            print("OP", json.dumps(["shape", shape]), flush=True)
            state.values["g"] = value


def run_child(spec: str, seed: int, memory_gib: float, timeout: float, profile: str | None = None,
              only: str | None = None, skip: str | None = None):
    limit = int(memory_gib * 2**30)

    def limits():
        # under an outer `ulimit -v` the inherited limit may be the lower one: keep the lower of the
        # two (a hard limit can only be lowered), and never fail the spawn over the limit itself
        cap = limit
        for current in resource.getrlimit(resource.RLIMIT_AS):
            if current != resource.RLIM_INFINITY:
                cap = min(cap, current)
        try:
            resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        except (ValueError, OSError):
            pass  # the inherited limit stays in force

    env = dict(os.environ)
    env.setdefault("OPENBLAS_NUM_THREADS", "1")
    args = [sys.executable, str(HERE), "--child", spec, "--seed", str(seed),
            "--op-timeout", str(OPERATION_TIMEOUT[0]), "--sweep-timeout", str(SWEEP_TIMEOUT[0])]
    if profile:
        args += ["--profile", profile]
    if only:
        args += ["--only", only]
    if skip:
        args += ["--skip", skip]
    proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            preexec_fn=limits if resource else None, env=env, cwd=HERE.parent.parent)
    try:
        out, err = proc.communicate(timeout=timeout)
        late = None
    except subprocess.TimeoutExpired:
        proc.kill()
        out, err = proc.communicate()
        late = f"timeout: the whole size past {timeout:.0f} s"
    results: dict = {}
    running = None
    for line in out.splitlines():
        if line.startswith("PROFILE "):
            return json.loads(line[8:]), None
        if line.startswith("START "):
            running = json.loads(line[6:])
        if line.startswith("OP "):
            name, record = json.loads(line[3:])
            results[name] = record
            running = None
    if running is not None:  # the operation under way when the child stopped
        crash = late or (err.strip().splitlines() or ["the child stopped"])[-1][:200]
        results[running] = {"time": float("nan"), "memory": 0, "error": crash, "status": "crash"}
    if not results:
        return None, late or (err.strip().splitlines() or ["no output"])[-1][:200]
    return results, None


# -- the ladder and its report --------------------------------------------------------------------


def exponent(sizes: list[int], values: list[float], floor: float) -> float | None:
    pairs = [(n, v) for n, v in zip(sizes, values) if v is not None and v > floor]
    if len(pairs) < 2:
        return None
    x, y = np.log([n for n, _ in pairs]), np.log([v for _, v in pairs])
    return float(np.polyfit(x, y, 1)[0])


def report(table: dict, sizes: list[int], ops: list) -> list:
    """Print the table per operation; return the flagged `(name, largest completed size)`."""
    def fmt(k):
        return "  -  " if k is None else f"{k:5.2f}"
    flagged = []
    head = "".join(f"{n:>17}" for n in sizes)
    print(f"\n{'operation':<26}{head}   k_t   k_t3   k_m  ×price  flag")
    for family, name, _, _ in ops:
        cells, ran, failed = [], [], []
        for n in sizes:
            r = table.get(n, {}).get(name)
            if not r:
                cells.append(f"{'-':>17}")
                continue
            status = r.get("status", "ok")
            if status in ("ok", "refused"):
                ran.append(n)
                mark = "R" if status == "refused" else " "
                cells.append(f"{r['time']:8.3f}s{r['memory'] / 2**20:6.0f}M{mark}")
            else:
                failed.append(n)
                cells.append(f"{status[:16]:>17}")
        kt = exponent(ran, [table[n][name]["time"] for n in ran], 0.01)
        kt3 = exponent(ran[-3:], [table[n][name]["time"] for n in ran[-3:]], 0.01)
        km = exponent(ran, [table[n][name]["memory"] for n in ran], 10 * 2**20)
        top = max(ran) if ran else None
        price = table.get(top, {}).get("price", {}).get("time") if top else None
        rel = f"{table[top][name]['time'] / price:6.1f}" if top and price else "   -  "
        flag = ((kt3 is not None and kt3 > TIME_EXPONENT) or (km is not None and km > MEMORY_EXPONENT)
                or bool(failed))
        print(f"{name[:25]:<26}{''.join(cells)}  {fmt(kt)}  {fmt(kt3)}  {fmt(km)}  {rel}  "
              + ("FLAG" if flag else ""))
        if flag and ran:
            flagged.append((name, top))
    print("\ncells: seconds, MiB added at peak, R = refused with numbers; k_t over all sizes, k_t3 over the "
          f"three largest; FLAG past n^{TIME_EXPONENT} (k_t3) or n^{MEMORY_EXPONENT} memory, or a failure")
    for n in sizes:
        for name, r in table.get(n, {}).items():
            if isinstance(r, dict) and r.get("error") and name != "shape":
                print(f"  {n}: {name}: {r['error'][:220]}")
    return flagged


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("sizes", nargs="?", default="250,500,1000,2000,4000,10000",
                    help="comma-separated rule counts of the synthetic grammars (default %(default)s)")
    ap.add_argument("--memory", type=float, default=16.0, help="address-space limit per size, GiB")
    ap.add_argument("--timeout", type=float, default=14400.0, help="seconds per size")
    ap.add_argument("--seed", type=int, default=0, help="the seed of the synthetic grammars")
    ap.add_argument("--child", help=argparse.SUPPRESS)
    ap.add_argument("--profile", help=argparse.SUPPRESS)
    ap.add_argument("--only", help="comma-separated operation names or families")
    ap.add_argument("--skip", help="comma-separated operation names or families to leave out")
    ap.add_argument("--json", help="write the table to this file")
    ap.add_argument("--no-real", action="store_true", help="skip the grammars in grammars/ and grammars/real/")
    ap.add_argument("--grammar", action="append", default=[],
                    help="check this grammar file instead of the bundled ones (repeatable)")
    ap.add_argument("--no-profile", action="store_true", help="do not profile flagged operations")
    ap.add_argument("--op-timeout", type=float, default=600.0, help="seconds per operation")
    ap.add_argument("--sweep-timeout", type=float, default=120.0, help="seconds for the sweep's first stage")
    a = ap.parse_args()
    OPERATION_TIMEOUT[0], SWEEP_TIMEOUT[0] = a.op_timeout, a.sweep_timeout
    if a.child:
        child(a.child, a.seed, a.profile, a.only, a.skip)
        return
    ops = _selected(_operations(), a.only, a.skip)
    sizes = [int(s) for s in a.sizes.split(",")]
    print(f"scfg scale check: sizes {sizes}, {a.memory:g} GiB per size, {a.op_timeout:g} s per operation, "
          f"seed {a.seed}, {len(ops)} operations\n", flush=True)
    real: dict = {}
    if a.grammar:
        files = [pathlib.Path(f) for f in a.grammar]
    elif a.no_real:
        files = []
    else:
        files = sorted(p for d in (GRAMMARS, GRAMMARS / "real") if d.is_dir()
                       for p in d.iterdir() if p.is_file() and p.suffix in (".json", ".cfg"))
    for path in files:
        res, err = run_child(str(path), a.seed, a.memory, a.timeout, only=a.only, skip=a.skip)
        real[path.name] = res or {"error": err}
        bad = {k: v for k, v in (res or {}).items() if k != "shape" and v.get("status") not in ("ok", "refused")}
        total = sum(v["time"] for k, v in (res or {}).items() if k != "shape" and v["time"] == v["time"])
        slow = sorted(((v["time"], k) for k, v in (res or {}).items() if k != "shape"), reverse=True)[:3]
        print(f"{path.name}: {(res or {}).get('shape', err)}  total {total:.2f} s; slowest "
              + ", ".join(f"{k} {t:.2f}s" for t, k in slow)
              + "".join(f"\n    FAIL {k}: {v['error'][:150]}" for k, v in bad.items()), flush=True)
    table: dict[int, dict] = {}
    for n in sizes:
        t = time.perf_counter()
        res, err = run_child(str(n), a.seed, a.memory, a.timeout, only=a.only, skip=a.skip)
        table[n] = res or {"error": err}
        print(f"size {n}: {(res or {}).get('shape', err)}  ({time.perf_counter() - t:.0f} s)", flush=True)
    flagged = report(table, sizes, ops)
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps({"sizes": sizes, "table": table, "real": real}, indent=1))
    if a.no_profile:
        return
    for name, n in flagged:
        out, err = run_child(str(n), a.seed, a.memory, a.timeout, profile=name)
        print(f"\nprofile: {name} at {n} rules\n" + (out if isinstance(out, str) else str(err)), flush=True)


if __name__ == "__main__":
    main()
