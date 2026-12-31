"""Laps (V.D21, V.D22, V.D24-V.D26) at δ = 0.01: every stage searches (stage 0 included); the collision reading
steers, the head-exact reading certifies at a refreshed head; the pace rule, the caps and the hold keeping the best
setting read; the cumulative head; statelessness; the grammar without a reachable cyclic component; the exact repeat
fraction below both readings; the certified (outward-rounded) bracket of the head-exact reading."""

import itertools
import pathlib

import numpy as np
import pytest

import scfg
from grammars import acyclic, branching, right_linear
from scfg.bases import DiversityBase, UnitBase
from scfg.errors import InvalidArgument, WrongType
from scfg.sweep.laps import ForcedLaw, HeadExactMeasure, Laps, heavy_head_forced, unite
from scfg.sweep.laps.head import head_masses

GRAMMARS = pathlib.Path(__file__).resolve().parent.parent / "grammars"
DELTA = 0.01
FAST_WALK = 1 << 18  # a smaller walk cap keeps the enumeration oracles quick


def text(t):
    return scfg.Grammar.from_text(t)


def stages(sw, upto):
    out, j = [], 0
    while sw.clock.end(j) <= upto:
        out.append(sw.stage(sw.clock.end(j)))
        j += 1
    return out


@pytest.fixture(scope="module")
def bushy():
    """`S → S S | a` at Diversity, δ = 0.01, to 10^4."""
    sw = Laps(branching(), budget=DELTA)
    return sw, stages(sw, 11_000)


@pytest.fixture(scope="module")
def chain():
    """`S → a S | b` at Diversity, δ = 0.01, to N = 25 (three stages, under a second)."""
    sw = Laps(right_linear(), budget=DELTA, walk_cap=FAST_WALK)
    return sw, stages(sw, 25)


def test_stage_zero_searches_and_the_stages_tile_the_counts(bushy):
    """V.D21, V.D24: stage 0 starts at the caller's law and searches like every stage; on `S → S S | a` its three draws
    already move the minimum."""
    sw, sts = bushy
    first = sts[0]
    assert first.readings[0].upper > DELTA and first.steps > 0 and any(p.startswith("L+") for p in first.path)
    (L, _), = first.ranges.values()
    assert L >= 1 and first.met and not first.held and first.walks == first.steps + 1
    for j, st in enumerate(sts):
        assert st.index == j and st.first == (1 if j == 0 else sts[j - 1].last + 1)
        assert st.draws == st.last - st.first + 1
        assert st.reading.lower <= st.reading.value <= st.reading.upper
        assert st.reading.upper <= st.collision_reading.upper + 1e-15  # the head's repeats never exceed its pairs
        assert len(st.readings) == st.steps + 1 and st.readings[-1].upper == st.reading.upper


def test_a_branching_component_meets_the_budget_at_every_stage(bushy):
    """Every stage meets δ = 0.01 by a few minimum steps under 200 nodes per draw; the base's heavy derivation leaves
    the stage law (its mass falls to zero) and stays in the head."""
    sw, sts = bushy
    for st in sts:
        assert st.met and not st.held and st.reading.upper <= DELTA and st.expected_nodes < 200
    assert all(p.startswith(("L+", "w:")) for st in sts for p in st.path)
    a = [d for d in sts[-1].head.derivations if d.size == 1][0]  # "a", the base's heaviest
    assert sts[-1].law.mass(a) == 0.0


@pytest.mark.slow
def test_a_branching_component_meets_the_budget_at_a_million_draws():
    """δ = 0.01: every stage to the one holding draw 10^6 meets the budget under 200 nodes per draw."""
    sw = Laps(branching(), budget=DELTA)
    st = sw.stage(1_000_000)
    assert all(s.met and s.expected_nodes < 200 for s in sw._stages)
    assert st.met


def test_the_cumulative_head_keeps_a_derivation_whose_mass_fell_to_zero(bushy):
    """V.D22: once in the head a derivation stays, scored exactly under every later law (here at mass zero)."""
    _, sts = bushy
    heads = [st.head for st in sts]
    for earlier, later in itertools.pairwise(heads):
        assert set(earlier.derivations) <= set(later.derivations)
    a = [d for d in heads[0].derivations if d.size == 1][0]
    st = sts[-1]
    assert a in st.head.derivations and st.law.mass(a) == 0.0
    masses = head_masses(st.law, st.head)
    assert masses[st.head.derivations.index(a)] == 0.0 and st.reading.head_mass == pytest.approx(masses.sum())


def test_a_no_choice_component_is_widened_and_meets_the_budget(chain):
    """On `S → a S | b` the minimum moves no mass (V.39(b)); the width grows and every stage to N = 25 meets δ = 0.01
    (under a second). The certificate stands at any head; with the closed-form bound at an entry into a no-choice component (V.D22) the walks complete."""
    sw, sts = chain
    widths = [st.ranges[("S",)][1] for st in sts]
    assert all(st.met for st in sts) and widths == sorted(widths) and widths[0] > 1
    assert any(p.startswith("w:") for st in sts for p in st.path)
    assert all(st.head_complete for st in sts)
    for st in sts:
        assert st.reading.upper <= st.collision_reading.upper + 1e-15 <= 1


def test_the_pace_rule_keeps_a_wide_no_choice_component_short():
    """The pace rule on `S → a S | b` at δ = 0.01: the minimum jumps geometrically (`L + d`, `d` up to the width), so the stage
    whose minimum must clear the earlier windows (stage 3, N = 68) takes 8 steps, one of them `L + 64`;
    every stage to N = 503 takes at most 15 steps (observed: 11 2 4 8 15 1), well below the cap of 64; the head walks
    end at once on the closed-form entry bound."""
    sw = Laps(right_linear(), budget=DELTA)
    sts = stages(sw, 503)
    steps = [st.steps for st in sts]
    assert all(st.met for st in sts) and max(steps) <= 16 and steps[3] <= 10
    assert any(p.startswith("L+") and int(p[2:].split(":")[0]) >= 32 for p in sts[3].path)
    assert all(st.head_complete for st in sts)


def test_json_value_at_diversity_meets_every_stage():
    """The main cyclic component's exit rules alternate (`value`, `object`, `array`); `L + 2` crosses the parity
    hump. At δ = 0.01 every stage to N = 1368 meets; ranges there: `chars` 2+4,
    `number` 2+4, `value` 6+1."""
    g = scfg.Grammar.load(str(GRAMMARS / "json_value.json"))
    sw = Laps(g, budget=DELTA)
    sts = stages(sw, 1368)
    assert all(st.met and not st.held for st in sts)
    assert any(p.startswith("L+2:value") for st in sts for p in st.path)
    assert sts[-1].ranges[sw.component_names[2]][0] >= 4


def test_the_search_crosses_a_parity_hump():
    """A cyclic component whose exit rules alternate (`V → s | O | A`, `O → {} | { V }`, `A → [] | [ V ]`): `L + 1`
    raises the collision, `L + 2` lowers it; the search takes `L + 2` steps and meets every stage."""
    q = text('V -> "s" | O | A\nO -> "{" "}" | "{" V "}"\nA -> "[" "]" | "[" V "]"').import_probabilities(
        {"V": [0.34, 0.33, 0.33], "O": [0.9, 0.1], "A": [0.9, 0.1]})
    sw = Laps(q, budget=DELTA)
    sts = stages(sw, 68)
    assert all(st.met for st in sts) and "L+2:V" in sts[0].path and "L+1:V" not in sts[0].path


def test_the_gap_is_the_movable_part():
    """When the history's own pairs exceed δ the collision reading can never meet, yet the search still steps
    (the pace gap excludes the fixed part). Here stage 0 holds under `step_cap = 2`, the next stage's fixed part is
    0.108 > δ, and that stage takes a step."""
    sw = Laps(branching(), budget=DELTA, step_cap=2)
    first, second = sw.stage(1), sw.stage(9)
    fixed = HeadExactMeasure(second.last, second.draws, ((first.law, first.draws),)).fixed_upper
    assert first.held and fixed > DELTA and second.steps >= 1


def test_a_grammar_without_a_reachable_cyclic_component_draws_the_base_and_names_enumeration():
    """V.D25: every stage is the base, `met` by its reading, the note names the derivation count; nothing refused."""
    sw = Laps(acyclic(), budget=DELTA)
    assert not sw.reaches_a_cyclic_component and Laps(branching(), budget=DELTA).reaches_a_cyclic_component
    sts = stages(sw, 200)
    for st in sts:
        assert st.law.is_base and st.steps == 0 and not st.held and st.met == (st.reading.upper <= DELTA)
        assert "7 derivations" in st.note and "Enumeration Sweep" in st.note
    assert not sts[-1].met
    assert Laps(acyclic(), budget=0.9).stage(1).met


def test_the_switch_comes_on_when_the_component_free_derivation_is_too_heavy():
    """`S → a | T`, `T → xT | y` at δ = 0.01: the switch is taken (stage 0) and kept; `S → a` leaves the law."""
    sw = Laps(text('S -> "a" | T\nT -> "x" T | "y"'), budget=DELTA, walk_cap=FAST_WALK)
    sts = stages(sw, 9)
    on = [st.switch for st in sts]
    assert any(on) and on == sorted(on)
    first = on.index(True)
    assert "switch" in sts[first].path and all(st.met for st in sts[first:])
    from scfg.derivation import Derivation
    tau = Derivation([p for p in sw.grammar.productions if p.key == ("S", 0)][0])  # S → a
    assert sw.base.probability("S", 0) > DELTA and sts[first].law.mass(tau) == 0.0


def test_a_node_cap_that_excludes_every_step_holds_at_the_start():
    """V.D24: no step within the node cap is eligible: the stage holds at the setting it started from (stage 0: the
    caller's law), `met` false, no certificate."""
    sw = Laps(branching(), budget=DELTA, node_cap=1.7)
    st = sw.stage(1)
    assert st.held and not st.met and st.steps == 0 and st.capped > 0 and st.candidates == 0 and st.law.is_base
    assert len(st.readings) == 1


def test_a_held_stage_installs_the_best_setting_it_read():
    """V.D24: the hold installs, among the settings the stop test read, the one of least head-exact reading — here the
    setting after the steps the cap allowed, not the start. (With `step_cap = 1` the pace rule admits only a step whose
    collision reading already meets δ, which the stop test then meets: a one-step hold needs `step_cap ≥ 2`.)"""
    sw = Laps(branching(), budget=DELTA, step_cap=2)
    st = sw.stage(1)
    assert st.held and not st.met and st.steps >= 1 and not st.law.is_base
    best = min(range(len(st.readings)), key=lambda i: st.readings[i].upper)
    assert best > 0 and st.readings[best].upper < st.readings[0].upper
    one = Laps(branching(), budget=DELTA, step_cap=1).stage(1)
    assert one.held and one.steps == 0 and one.law.is_base


def test_draws_are_a_function_of_seed_and_count_alone():
    """V.D26: the same seed and count give the same derivation whatever the order of stages and the batching."""
    t = 'S -> S S | "a"'
    a, b = Laps(text(t), budget=DELTA), Laps(text(t), budget=DELTA)
    counts = [1, 2, 5, 40, 200]
    forward = {c: a.draw(c, seed=7) for c in counts}
    backward = {c: b.draw(c, seed=7) for c in reversed(counts)}
    assert forward == backward
    one = list(itertools.islice(a.draws(seed=3, start=1), 1000))
    ten = [x for k in range(10) for x in itertools.islice(b.draws(seed=3, start=1 + 100 * k), 100)]
    assert one == ten
    for j in range(a.clock.stage_of(1000) + 1):
        assert a.stage(a.clock.end(j)).ranges == b.stage(b.clock.end(j)).ranges


def test_a_stage_is_cached_and_found_by_any_count_in_it(bushy):
    sw, sts = bushy
    st = sts[3]
    assert sw.stage(st.first) is st and sw.stage(st.last) is st


def test_bad_counts_seeds_budgets_and_caps_are_refused():
    sw = Laps(branching(), budget=DELTA)
    for bad in (0, -1):
        with pytest.raises(InvalidArgument):
            sw.stage(bad)
    for bad in (1.5, True):
        with pytest.raises(WrongType):
            sw.stage(bad)
    for budget in (0, 1, -0.1):
        with pytest.raises(InvalidArgument):
            Laps(branching(), budget=budget)
    for kw in (dict(head_cap=0), dict(walk_cap=0), dict(step_cap=-1), dict(node_cap=0)):
        with pytest.raises(InvalidArgument):
            Laps(branching(), **kw)
    with pytest.raises(WrongType):
        sw.draw(1, seed="x")


def test_a_bare_grammar_is_priced_at_the_diversity_base_by_default():
    """Laps prices a bare grammar at the Diversity charge by default: the default base is Diversity; a PricedGrammar is its own base; others by name."""
    g = scfg.Grammar.load(str(GRAMMARS / "json_value.json"))
    assert isinstance(Laps(g).base.base, DiversityBase)
    unit = Laps(g, base=UnitBase())
    assert isinstance(unit.base.base, UnitBase)
    assert Laps(unit.base).base is unit.base
    assert isinstance(unit.stage(1).law, ForcedLaw)


def test_a_real_fragment_runs_its_first_stages():
    """A real fragment at Diversity, δ = 0.01: the stages are computed, every reading bracketed, the records
    consistent."""
    g = scfg.Grammar.load(str(GRAMMARS / "json_value.json"))
    sw = Laps(g, budget=DELTA)
    for st in stages(sw, 70):
        assert st.reading.lower <= st.reading.upper <= st.collision_reading.upper + 1e-15
        assert st.expected_nodes >= 1 and (st.met == (st.reading.upper <= DELTA))
        assert set(st.ranges) == {sw.component_names[i] for i in sw.components}
        d = sw.draw(st.last, seed=1)
        assert np.isfinite(st.law.log_mass(d))


# -- the exact repeat fraction -------------------------------------------------------------------------------------


def exact_bracket(sw, j, floor=1e-4, cap=5_000, walk_cap=1 << 20):
    """The exact expected repeat fraction at stage `j`'s end, bracketed: below, `Σ rep_τ / N` over the derivations
    enumerated above a mass floor under every stage law (each `rep_τ ≥ 0`); above, the head-exact reading at that
    enumerated set united with the stage's head (a head-exact reading at any head bounds the exact fraction, and a
    larger head reads lower)."""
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
    return lower, upper


def chain_exact(sw, j, eps=1e-18):
    """On `S → a S | b` a derivation is its number `t` of `a`s and a forced law gives it
    `(1/w) Σ_{L ≤ r ≤ min(t, L+w−1)} P(a)^{t−r} P(b)` (`r` forced stays, then the caller's overrun; checked against
    `log_mass` below): the exact repeat fraction at stage `j`'s end, bracketed by the mass past the sum's end."""
    sts = [sw.stage(sw.clock.end(i)) for i in range(j + 1)]
    pa, pb = sw.base.probability("S", 0), sw.base.probability("S", 1)
    top = max(L + w - 1 for L, w in (st.ranges[("S",)] for st in sts))
    t = np.arange(top + int(np.ceil(np.log(eps) / np.log(pa))) + 2)
    cols = []
    for st in sts:
        L, w = st.ranges[("S",)]
        hi = np.minimum(t, L + w - 1)
        cnt = np.maximum(hi - L + 1, 0)
        cols.append(np.where(cnt > 0, pa ** (t - hi) * (1 - pa ** cnt) / (1 - pa) * pb / w, 0.0))
    a = np.column_stack(cols)
    n = np.array([st.draws for st in sts], dtype=float)
    N = sts[-1].last
    lower = float(np.clip(a @ n - 1 + np.prod((1 - a) ** n, axis=1), 0, None).sum()) / N
    left = np.clip(1 - a.sum(axis=0), 0, None)
    return lower, lower + float((n @ left) ** 2) / 2 / N, a


def test_the_chain_oracle_is_the_forced_law():
    """The closed form of `chain_exact` is the forced law's sum over decorations (`log_mass`)."""
    from scfg.derivation import Derivation
    sw = Laps(right_linear(), budget=DELTA, walk_cap=FAST_WALK)
    st = sw.stage(sw.clock.end(1))
    _, _, a = chain_exact(sw, 1)
    step, stop = sw.grammar.productions
    d = Derivation(stop)
    for t in range(len(a)):
        if t in (0, 1, 7, 40, 300, 511, len(a) - 1):
            assert st.law.mass(d) == pytest.approx(a[t, 1], rel=1e-10, abs=1e-300)
        d = Derivation(step, (d,))


@pytest.mark.parametrize("make,upto", [(branching, 25), (right_linear, 68)])
def test_the_exact_repeat_fraction_lies_below_both_readings(make, upto):
    """V.38 ("a law meeting the budget at ℛ meets it at the exact measure") and V.41 ("A fixed setting with
    `met = true` meets the budget at the head-exact measure, hence at the exact measure"): at the fixed setting of
    every stage, exact ≤ head-exact ℛ̄ ≤ collision ℛ̄; a met stage repeats at most δ. `S → a S | b` reads the exact fraction in closed form; `S → S S | a` brackets it by enumeration."""
    sw = Laps(make(), budget=DELTA, walk_cap=FAST_WALK)
    for j, st in enumerate(stages(sw, upto)):
        lower, upper = chain_exact(sw, j)[:2] if make is right_linear else exact_bracket(sw, j)
        assert lower <= upper * (1 + 1e-12) + 1e-15
        if make is branching:  # the enumeration's upper end is a head-exact reading at a larger head
            assert upper <= st.reading.upper * (1 + 1e-12) + 1e-15
        assert lower <= st.reading.upper * (1 + 1e-12) + 1e-15
        assert st.reading.upper <= st.collision_reading.upper + 1e-15
        if st.met:
            assert lower <= DELTA



# -- the cost mode (budget=None, node_cap required) -------------------------------------------------------------


def test_the_cost_mode_needs_a_node_cap():
    with pytest.raises(InvalidArgument, match="repeat budget or a node cap"):
        Laps(branching(), budget=None)
    with pytest.raises(InvalidArgument):
        Laps(branching(), budget=None, node_cap=0)


@pytest.fixture(scope="module")
def costly():
    """`S → S S | a` at Diversity in the cost mode, 50 expected nodes per draw, to N = 10^4."""
    sw = Laps(branching(), budget=None, node_cap=50)
    return sw, stages(sw, 11_000)


def test_the_cost_mode_stays_under_its_cap_and_installs_the_least_reading(costly):
    """V.D24's cost mode: every stage's expected nodes ≤ the cap; the steps lower the collision reading; the installed
    setting is the least head-exact reading read; `met` is None and nothing is held; the cap binds."""
    sw, sts = costly
    for st in sts:
        assert st.met is None and not st.held and st.expected_nodes <= 50
        coll = [r.collision_upper for r in st.readings]
        assert all(b < a for a, b in itertools.pairwise(coll))
        assert st.reading.lower <= st.reading.upper <= st.collision_reading.upper + 1e-15
        least = min(r.upper for r in st.readings)  # re-read at a larger head, the least reads no higher
        assert st.reading.upper <= least * (1 + 1e-12) + 1e-15
    assert any(st.capped > 0 for st in sts)
    assert "cost mode" in repr(sts[-1])


def test_the_cost_mode_at_the_base_size_installs_the_base():
    """A ceiling at the caller's own expected size admits no step that adds nodes: every stage is the base (here every
    step of `S → S S | a` adds nodes), with its reading reported."""
    q = DiversityBase().build(branching())
    sw = Laps(q, budget=None, node_cap=q.expected_size() * (1 + 1e-12))
    for st in stages(sw, 70):
        assert st.law.is_base and st.steps == 0 and st.met is None and st.reading.upper > 0


def test_the_cost_mode_on_an_acyclic_grammar_reports_the_base():
    sw = Laps(acyclic(), budget=None, node_cap=10)
    for st in stages(sw, 70):
        assert st.law.is_base and st.met is None and "Enumeration Sweep" in st.note


def test_the_cost_mode_is_stateless():
    """V.D26 in the cost mode: the same seed and count give the same derivation whatever the batching."""
    a = Laps(branching(), budget=None, node_cap=40)
    b = Laps(branching(), budget=None, node_cap=40)
    one = list(itertools.islice(a.draws(seed=5, start=1), 600))
    six = [x for k in range(6) for x in itertools.islice(b.draws(seed=5, start=1 + 100 * k), 100)]
    assert one == six


# -- the head-exact reading is certified (outward rounding) ---------------------------------------------------------------


def test_the_head_exact_bracket_is_outward_and_contains_an_exact_reading():
    """V.D22: "the cross collision masses read through certified readings (V.D13(d): a bracket `ℛ̲ ≤ ℛ ≤ ℛ̄` under
    outward rounding ...)". At every stage of `S → S S | a`: the log-mass brackets contain the float log masses (a
    derivation off the support is exactly zero), and the head-exact bracket contains the reading recomputed in exact
    rational arithmetic at the float head masses from the collision bracket's ends — the head's terms move the ends
    outward, never by a guessed margin."""
    from fractions import Fraction

    sw = Laps(branching(), budget=DELTA)
    for st in stages(sw, 600):
        lo, hi = st.law.log_masses_bracket(st.head.derivations)
        val = st.law.log_masses(st.head.derivations)
        fin = np.isfinite(val)
        assert np.all(lo[fin] <= val[fin]) and np.all(val[fin] <= hi[fin]) and np.all(hi[fin] - lo[fin] < 1e-9)
        assert np.all(lo[~fin] == -np.inf) and np.all(hi[~fin] == -np.inf)  # off the support: exactly zero
        history = tuple((s.law, s.draws) for s in sw._stages[:st.index])
        m = HeadExactMeasure(st.last, st.draws, history)
        r = m.reading(st.law, st.head)
        assert r.lower <= r.value <= r.upper
        # exact arithmetic at the float head masses: the true reading at those masses lies inside the bracket
        a = [Fraction(float(x)) for x in head_masses(st.law, st.head)]
        hist = [[Fraction(float(x)) for x in head_masses(mu, st.head)] for mu, _ in history]
        ns = [n for _, n in history] + [st.draws]
        coll = rep = Fraction(0)
        for t in range(len(a)):
            col = [h[t] for h in hist] + [a[t]]
            coll += sum(Fraction(n * (n - 1), 2) * x * x for n, x in zip(ns, col))
            coll += sum(ns[i] * ns[k] * col[i] * col[k] for i in range(len(ns)) for k in range(i + 1, len(ns)))
            miss = Fraction(1)
            for n, x in zip(ns, col):
                miss *= (1 - x) ** n
            rep += sum(n * x for n, x in zip(ns, col)) - 1 + miss
        exact_upper = Fraction(r.collision_upper) - coll / st.last + rep / st.last
        exact_lower = Fraction(r.collision_lower) - coll / st.last + rep / st.last
        assert Fraction(r.upper) >= exact_upper and Fraction(r.lower) <= max(exact_lower, Fraction(0))
