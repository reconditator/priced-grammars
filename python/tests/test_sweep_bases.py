"""One sweep for every base: `Sweep(g, base=...)` with the unit, flat and Diversity bases and a law brought by
IMPORT, drawn top-down at the base's own charge lifted by copying onto the counter classes
(V.30(a), (c): PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install, PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart). On the battery the door share vector, solved charges and outputs, formed on request, equal the
materialised oracle's copy for copy, and the oracle's charge is the lifted one (a cut base's frozen charge
copied, never re-based); on the four real grammars every base sweeps to counts 100 and 1,000 (slow)."""

import math
import pathlib
import time

import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg import Grammar, UnitCharge
from scfg.bases import DiversityBase, FlatBase, UnitBase
from scfg.sweep import Sweep


def _imported(g):
    """A law brought from outside: the unit base's rows, read through IMPORT at the step charge."""
    u = g.price(charge=UnitCharge())
    return g.import_probabilities(u.probabilities.array)


BASES = {
    "unit": lambda g: Sweep(g, budget=0.3, base=UnitBase()),
    "flat": lambda g: Sweep(g, budget=0.3, base=FlatBase()),
    "diversity": lambda g: Sweep(g, budget=0.3, base=DiversityBase()),
    "imported": lambda g: Sweep(_imported(g), budget=0.3),
}


@pytest.mark.parametrize("base", list(BASES))
@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_every_base_draws_top_down_with_the_oracles_shares(make, base):
    """For every class the oracle skeleton has: the copy count, and every copy's share `m`, solved charge
    through `Γ̄(·)`, class solved charge `Γ̄` and output `P` computed lazily equal the materialised pricing's;
    the output is the stage law's row `μ` (V.30(c), PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart: one share vector per positive charge on `G^𝒥`); the
    start row's shares and `Γ̄(s*)` agree; and the oracle's charge is the base's own lifted by copying."""
    sw = BASES[base](make())
    st = sw.stage(sw.clock.end(1))
    assert st.tables is not None  # drawn top-down whatever the base, a cut base included
    pr, product = st.oracle()
    g = sw.grammar
    log_gamma = scfg.flat.log_law(sw.base.charge)
    assert not pr.cut  # G^𝒥 is priced whole at the lifted charge, never re-based on its cut
    for q in pr.grammar.productions:
        origin = product.origin[q.key]
        if origin is None:  # the fresh start: its content's step value
            assert pr.charge[q.key] == pytest.approx(1.0)
            continue
        assert math.log(pr.charge[q.key]) == pytest.approx(log_gamma[origin], rel=1e-12, abs=1e-12)
        R, k = product.rule_state[q.rule]
        kvec = tuple(product.rule_state[s][1] for s in q.refs)
        v = st.tables.visit(g.rule_positions[R], k, origin, kvec)
        assert v.solved_charge == pytest.approx(pr.solved_charge[q.rule], rel=1e-8)
        assert v.prod_solved_charge == pytest.approx(pr.solved_charge_through[q.key], rel=1e-8)
        assert v.m == pytest.approx(pr.shares[q.key], rel=1e-8)
        assert pytest.approx(pr.probabilities[q.key], rel=1e-8) == v.P and pytest.approx(v.mu, rel=1e-10) == v.P
    ks, qk, gbar_star, m_star = st.tables.start_row(st.member)
    start = pr.grammar.rule(pr.grammar.start)
    assert gbar_star == pytest.approx(pr.solved_charge[pr.grammar.start], rel=1e-8)
    oracle_m = {product.start_state[p.key]: pr.shares[p.key] for p in start}
    oracle_q = {product.start_state[p.key]: pr.probabilities[p.key] for p in start}
    for i, k in enumerate(ks):  # the stage law's start row: the oracle's output and shares
        assert m_star[i] == pytest.approx(oracle_m[int(k)], rel=1e-8)
        assert qk[i] == pytest.approx(oracle_q[int(k)], rel=1e-8)


def test_a_diversity_sweep_is_one_call_and_draws_the_same_stage_laws():
    """`Sweep(g, base=DiversityBase())` is the whole call: the stages equal those of the same law read at
    the unit charge (a stage law reads only the base's law), and the cut base is drawn top-down."""
    g = Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    sw = Sweep(g, budget=0.2, base=DiversityBase())
    assert sw.base.cut
    same_law = Sweep(DiversityBase().build(g, charge=UnitCharge()), budget=0.2)
    for count in (3, 9, 25):
        a, b = sw.stage(count), same_law.stage(count)
        assert a.frontier == b.frontier and a.strength == pytest.approx(b.strength, rel=1e-6)
        assert a.tables is not None
        d, visits = a.draw(np.random.default_rng(count), record=True)
        assert d.rule == g.start and len(visits) == d.size
        assert all(pytest.approx(v.mu, rel=1e-10) == v.P for v in visits)


def test_a_cut_base_charge_below_the_smallest_double_keeps_its_digits():
    """A frozen charge whose float view is zero (Diversity on a deep, highly varied grammar) is lifted in
    logarithms: the class solved charges and the shares are read in logs, so every visit's log share is
    finite and the output is the stage law's row."""
    rules = ['S -> T S | "end"', "T -> L8 L8 | L8"]  # T's productions charged 1/eff(L8)^2, 1/eff(L8)
    rules += [f"L{i + 1} -> L{i} L{i} | L{i} L{i} \"x\"" for i in range(8)]  # eff squares level by level
    rules += ["L0 -> " + " | ".join(f'"t{j}"' for j in range(40))]
    g = Grammar.from_text("\n".join(rules))
    base = DiversityBase().build(g)
    assert np.any(base.charge.array == 0.0) and np.all(np.isfinite(base.charge.log))  # below a double
    sw = Sweep(g, budget=0.05, base=DiversityBase())
    st = sw.stage(50)
    d, visits = st.draw(np.random.default_rng(1), record=True)
    assert all(np.isfinite([v.log_m, v.log_solved_charge, v.log_prod_solved_charge]).all() for v in visits)
    assert all(pytest.approx(v.mu, rel=1e-9) == v.P for v in visits)
    zero = base.charge.array == 0.0
    assert any(zero[v.production] for v in visits)  # a production charged below a double was visited


# -- the real grammars: every base, counts 100 and 1,000 -------------------------------------------------

REAL = ["c", "java", "python", "plsql"]
REAL_BASES = {
    "unit": lambda g: Sweep(g, base=UnitBase()),
    "flat": lambda g: Sweep(g, base=_flat_or_named(g)),
    "diversity": lambda g: Sweep(g, base=DiversityBase()),
    "imported": lambda g: Sweep(_imported(g)),
}


def _flat_or_named(g):
    """`FlatBase()`, or on C and Java, where it is refused, the flat law at the largest certified
    parameter the refusal names (the law `docs/SCALE.md` measures)."""
    try:
        scfg.flat.unit_parameter(g)
        return FlatBase()
    except scfg.Unrepresentable as err:
        return FlatBase(err.parameter)


@pytest.mark.slow
@pytest.mark.parametrize("base", list(REAL_BASES))
@pytest.mark.parametrize("name", REAL)
def test_every_base_sweeps_the_real_grammars(name, base, record_property):
    """Stages at counts 100 and 1,000 and 20 draws at each, at δ = 0.01, from every base: the draws are
    derivations of the caller's grammar; the times are recorded (`docs/SCALE.md` has the table)."""
    g = Grammar.load(str(pathlib.Path(__file__).resolve().parents[1] / "grammars" / "real" / f"{name}.json"))
    t0 = time.perf_counter()
    sw = REAL_BASES[base](g)
    record_property("build_s", round(time.perf_counter() - t0, 2))
    for count in (100, 1000):
        t0 = time.perf_counter()
        st = sw.stage(count)
        record_property(f"stage_{count}_s", round(time.perf_counter() - t0, 2))
        assert st.tables is not None and st.frontier >= 1
        t0 = time.perf_counter()
        for i in range(20):
            d = sw.draw(count + i, seed=1)
            assert d.rule == g.start and d.size >= 1
        record_property(f"draw_{count}_ms", round((time.perf_counter() - t0) / 20 * 1e3, 1))
    if base == "diversity":  # the cut base's visits carry finite log shares and draw the stage law's row
        _, visits = sw.stage(100).draw(np.random.default_rng(3), record=True)
        assert all(np.isfinite(v.log_m) and pytest.approx(v.mu, rel=1e-8) == v.P for v in visits[:2000])
