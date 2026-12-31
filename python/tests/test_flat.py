"""The flat law: counting series, singular point, uniform within size, the parameter rule (G68)."""

import dataclasses
import itertools
import math
import pathlib
import warnings

import numpy as np
import pytest

from grammars import BATTERY, acyclic, branching, right_linear
from scfg import (
    FlatBase,
    Grammar,
    InvalidArgument,
    Refused,
    StallWarning,
    Sweep,
    Undecided,
    UnitCharge,
    Unrepresentable,
    bases,
    flat,
)
from scfg.counting import SizeTables


def test_counting_series_closed_forms():
    # S → S S | a: C = x(1 + C²), least root (1 − √(1 − 4x²)) / (2x); singular point 1/2
    g = branching()
    for x in (0.1, 0.3, 0.49):
        C = flat.counting_series(g, x)[0]
        assert abs(C - (1 - np.sqrt(1 - 4 * x * x)) / (2 * x)) < 1e-9
    assert abs(flat.singular_point(g) - 0.5) < 1e-6
    # S → a S | b: C = x/(1 − x), singular point 1
    assert abs(flat.counting_series(right_linear(), 0.25)[0] - 0.25 / 0.75) < 1e-12
    assert abs(flat.singular_point(right_linear()) - 1.0) < 1e-6
    assert flat.singular_point(acyclic()) == float("inf")


def test_refused_at_and_above_the_singular_point():
    with pytest.raises(Refused):
        flat.counting_series(branching(), 0.5)
    with pytest.raises(Refused):
        flat.flat_law(branching(), 0.7)


@pytest.mark.parametrize("make", BATTERY)
def test_flat_law_is_uniform_within_every_size(make):
    """ℙ_x(τ | |τ| = n) = 1/d_n: S_n(2) · d_n = p_n² exactly (Cauchy–Schwarz with equality)."""
    g = make()
    p = flat.flat_law(g)
    T = SizeTables.of(p, horizon=14)
    s = g.start
    from scfg.counting import counting_sequence

    counts = counting_sequence(g, 14)
    x = flat.unit_parameter(g)
    log_C = flat.log_counting_series(g, x)[g.start_index]
    for n in range(1, 15):
        d = counts[n]
        if d:
            assert abs(float(T.mass2(s)[n]) * float(d) - T.mass(s)[n] ** 2) <= 1e-12 * T.mass(s)[n] ** 2
            # and p_n = d_n x^n / 𝒞_s(x) (I.29(c))
            assert abs(T.mass(s)[n] - math.exp(math.log(d) + n * math.log(x) - log_C)) < 1e-12
            assert abs(T.log_count(s)[n] - math.log(d)) < 1e-12


@pytest.mark.parametrize("make", BATTERY)
def test_parameter_rule_matches_the_unit_base(make):
    g = make()
    x = flat.unit_parameter(g)
    unit = g.price(charge=UnitCharge())
    assert x < flat.singular_point(g)
    assert abs(flat.expected_size(g, x)[g.start_index] - unit.solved_charge[g.start]) < 1e-9
    # the flat base's expected size equals the unit base's (both at the unit charge)
    p = flat.flat_law(g, x)
    assert abs(p.solved_charge[g.start] - unit.solved_charge[g.start]) < 1e-8


@pytest.mark.parametrize("make", BATTERY)
def test_flat_law_rows_reproduce_through_the_chart(make):
    g = make()
    x = flat.unit_parameter(g)
    p = flat.flat_law(g, x)
    assert isinstance(p.family, UnitCharge)
    assert np.allclose(p.probabilities.array, flat.flat_rows(g, x), rtol=1e-9)
    q = flat.flat_law(g, x, charge=None)  # the same law read at the step charge
    assert np.allclose(q.probabilities.array, p.probabilities.array, rtol=1e-9)


def test_one_size_grammar_takes_parameter_one():
    g = Grammar.from_text('S -> "a" | "b"')
    assert flat.unit_parameter(g) == 1.0


def test_expected_size_increases_in_x():
    g = branching()
    values = [flat.expected_size(g, x)[0] for x in (0.1, 0.2, 0.3, 0.4, 0.4999)]
    assert all(a < b for a, b in itertools.pairwise(values))
    assert values[-1] > 10  # unbounded toward the singular point (I.30(b))


def test_is_flat_detects_flat_laws_only():
    g = branching()
    assert flat.is_flat(g, flat.flat_rows(g, 0.3))
    chain = Grammar.from_text('''
        S -> "s" S | T
        T -> T T | "(" T ")" | D
        D -> "0" | "1"
    ''')
    assert flat.is_flat(chain, flat.flat_rows(chain, 0.2))
    assert not flat.is_flat(chain, chain.price().probabilities.array)



def test_is_flat_accepts_one_derivation_per_size():
    """A grammar with at most one derivation of each size has every strictly positive law uniform within every
    size, telescoping or not: W-V.20's `S → e | ⟨T⟩`, `T → ⟨T⟩ | c` at rows `(9/10, 1/10)`, `(1 − u, u)` does not
    telescope (`ln(1 − u) − ln u + ln(9/10) ≠ ln(1/10)`) and passes; a grammar with two derivations of one size
    at a non-telescoping law does not."""
    g = Grammar.from_text('''
        S -> "e" | T
        T -> T | "c"
    ''')
    rows = np.array([0.9, 0.1, 1 - 1e-3, 1e-3])
    assert flat.one_derivation_per_size(g)
    assert flat.is_flat(g, rows)
    two = Grammar.from_text('''
        S -> "e" | T | "a" S
        T -> T | "c"
    ''')
    assert not flat.one_derivation_per_size(two)
    assert not flat.is_flat(two, np.array([0.5, 0.2, 0.3, 0.6, 0.4]))


@pytest.mark.parametrize("text, expected", [
    ('S -> "a" S | "b"', True),                         # sizes 1, 2, 3, ...: one each
    ('S -> "a" T | "e"\nT -> "b" S | "f" "g"', True),  # a two-rule cycle, exits on both rules at distinct residues
    ('S -> A B\nA -> "a" | C\nC -> "c"\nB -> "b"', True),   # finite: sizes 3 and 4
    ('S -> "a" S | "b" | "c"', False),                  # two exits of one size
    ('S -> "a" S | "b" | B\nB -> "c"', False),         # exits of sizes 1 and 2 on a cycle of length 1
    ('S -> S S | "a"', False),                          # branching
    ('S -> "a" S | "b" S | "c"', False),                # two stays
    ('S -> A B\nA -> "a" | C\nC -> "c"\nB -> "b" | D\nD -> "d"', False),  # sizes 3, 4, 4, 5
])
def test_one_derivation_per_size_against_the_counts(text, expected):
    """The exact decision agrees with the derivation counts of the size tables to size 60."""
    g = Grammar.from_text(text)
    tables = SizeTables.of(g.price(), horizon=60)
    tables.extend(60)
    counted = all(np.max(tables.count(r)[1:61]) <= 1 for r in g.rules)
    assert flat.one_derivation_per_size(g) is expected
    assert counted is expected

def _unit_chain_witness() -> Grammar:
    """The start's long derivations pass through a 60-rule unit chain into a branching component, so the
    blow-up of `n̄` at the singular point (I.30(b)) carries a weight of `x^60 ≈ 1e-18`."""
    rules = 'S -> "a" | "b" | "c" | U0\n' + "\n".join(f"U{i} -> U{i+1}" for i in range(60)) + '\nU60 -> L\nL -> L L | "d"'
    return Grammar.from_text(rules)


def test_parameter_rule_refuses_where_the_floats_cannot_reach_the_target():
    """`x_U` exists strictly below the singular point (I.30(b)), but here within rounding of it;
    the parameter rule refuses with the certified facts instead of returning another parameter, and the
    flat base is refused with it. The flat law at the named parameter is still built when asked."""
    g = _unit_chain_witness()
    with pytest.raises(Unrepresentable) as info:
        flat.unit_parameter(g)
    err = info.value
    assert isinstance(err, Refused)
    assert err.target == pytest.approx(flat.unit_expected_size(g), rel=1e-12)
    assert err.reached < err.target  # the gap, certified at the largest certified parameter
    assert err.parameter < err.refused_at <= err.parameter * (1 + 1e-12)
    assert flat.expected_size(g, err.parameter)[g.start_index] == pytest.approx(err.reached, rel=1e-9)
    with pytest.raises((Refused, Undecided)):
        flat.expected_size(g, err.refused_at)
    assert "n̄_U" in err.reason and "FlatBase(x)" in err.reason
    with pytest.raises(Unrepresentable):
        g.flat_base()
    with pytest.raises(Unrepresentable):
        flat.flat_law(g)
    p = FlatBase(err.parameter).build(g)  # by name, at the parameter the refusal reports
    assert p.spectral_radius() < 1
    assert p.solved_charge[g.start] == pytest.approx(err.reached, rel=1e-8)


REAL = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real"
REAL_STARTS = {"c": "compilationUnit", "java": "compilationunit", "python": "file_input", "plsql": "sql_script"}


def _real(name: str) -> Grammar:
    return Grammar.load(str(REAL / f"{name}.json"), start=REAL_STARTS[name])


@pytest.mark.slow
@pytest.mark.parametrize("name, reached, target", [("c", 2.000386, 2.816409), ("java", 4.081511, 8.250657)])
def test_flat_base_is_refused_on_c_and_java(name, reached, target):
    """C and Java: `x_U` is a relative ≈ 2e-20 below the singular point, beyond the doubles. The flat
    base is refused there, naming the largest certified parameter (where the law's expected size is 2.0004 and
    4.08 against n̄_U = 2.82 and 8.25) and the gap."""
    g = _real(name)
    with pytest.raises(Unrepresentable) as info:
        g.flat_base()
    err = info.value
    assert err.target == pytest.approx(target, rel=1e-6)
    assert err.reached == pytest.approx(reached, rel=1e-5) and err.reached < err.target
    assert (err.refused_at - err.parameter) <= 1e-12 * err.refused_at
    assert err.parameter < flat.singular_bracket(g).hi
    p = FlatBase(err.parameter).build(g)  # the old law, by name
    assert p.spectral_radius() < 1 and np.all(np.isfinite(p.solved_charge.array))
    assert p.solved_charge[g.start] == pytest.approx(err.reached, rel=1e-8)


@pytest.mark.slow
@pytest.mark.parametrize("name", ["python", "plsql"])
def test_flat_base_meets_the_unit_base_on_python_and_plsql(name):
    """Python and PL/SQL: `x_U` is representable (1 − x_U/x_G ≈ 1.2e-6 and 2.1e-4); the flat base's
    expected size is the unit base's."""
    g = _real(name)
    target = flat.unit_expected_size(g)
    p = g.flat_base()
    assert p.solved_charge[g.start] == pytest.approx(target, rel=1e-9)
    assert flat.unit_parameter(g) < flat.singular_bracket(g).lo


SMALL = ["expr.json", "json_value.json", "c_smallfunc.json", "python_smallfunc.json", "sexpr.cfg"]


@pytest.mark.parametrize("name", SMALL)
def test_flat_base_meets_the_unit_base_on_the_small_grammars(name):
    g = Grammar.load(str(REAL.parent / name))
    with warnings.catch_warnings():
        warnings.simplefilter("error", StallWarning)  # no stall predicted on these
        p = g.flat_base()
    assert p.solved_charge[g.start] == pytest.approx(flat.unit_expected_size(g), rel=1e-9)
    guard = bases.stall_guard(p)
    assert guard.resolved and 0.5 <= guard.ratio <= 1  # 0.55–0.90 measured (2026-10-19)


# -- the stall guard: V.24(l)'s floor read before a run (V.24(b), (l)) ----------------------------------
# V.24(l): "every size L and every c ≥ 0 with D_{<L} ≤ cN (the floors are positive when
# δ + c < 1 − 1/e and say nothing otherwise): … 𝔼_{μ_j}|τ| ≥
# (1 − (δ + c)/(1 − 1/e)) · m_P(L)" — (l7) "for every L at or beyond the stage's frontier", (l6) under the
# rising factor; (l4) "m_P(L) = (n̄_P − 𝔼_P[|τ|; |τ| < L]) / P(|τ| ≥ L)".


def _oracle_floor(g, x, N, delta, c):
    """L_c, m_P(L_c) and the floor from the exact counting sequence and the flat law's closed form p_n = d_n x^n / 𝒞(x)."""
    from scfg.counting import counting_sequence

    counts = counting_sequence(g, 80)
    short = np.cumsum(counts)  # short[L − 1] = D_{<L}
    L = max(L for L in range(1, 80) if short[L - 1] <= c * N)
    C = flat.counting_series(g, x)[0]
    q = [counts[n] * x ** n / C for n in range(L)]
    nbar = flat.expected_size(g, x)[0]
    m = (nbar - sum(n * qn for n, qn in enumerate(q))) / (1 - sum(q))
    return L, int(short[L - 1]), m, (1 - (delta + c) / (1 - math.exp(-1))) * m


def test_stall_guard_is_v24l_floor_on_a_closed_form():
    """S → S S | a at the flat law x = 0.45: L_c is the largest L with D_{<L} ≤ c·N (exact counting sequence),
    m_P(L_c) the conditional mean from the closed form, the floor (1 − (δ + c)/(1 − 1/e))·m_P(L_c)."""
    g = branching()
    x, N, delta = 0.45, 100, 0.01
    p = FlatBase(x).build(g)
    guard = bases.stall_guard(p, N, delta)
    c = (1 - math.exp(-1) - delta) / 2
    L, short, m, floor = _oracle_floor(g, x, N, delta, c)
    assert guard.c == pytest.approx(c, rel=1e-15) and guard.budget == delta and guard.draws == N
    assert guard.size == L and guard.short == pytest.approx(short, rel=1e-12)
    assert guard.mean == pytest.approx(flat.expected_size(g, x)[0], rel=1e-12)
    assert guard.mean_beyond == pytest.approx(m, rel=1e-9)
    assert guard.coefficient == pytest.approx(1 - (delta + c) / (1 - math.exp(-1)), rel=1e-15)
    assert guard.floor == pytest.approx(floor, rel=1e-9) and guard.ratio == pytest.approx(floor / L, rel=1e-12)
    # an explicit c, and a larger budget, move L_c and the coefficient the same way
    for delta2, c2 in ((0.05, 0.2), (0.3, 0.01)):
        g2 = bases.stall_guard(p, N, delta2, c2)
        L2, _, m2, floor2 = _oracle_floor(g, x, N, delta2, c2)
        assert g2.size == L2 and g2.floor == pytest.approx(floor2, rel=1e-9)
    # the guard reads any base: the unit base's counting sequence is the same
    assert bases.stall_guard(g.unit_base(), N, delta).size == L


def test_stall_guard_floor_bounds_the_stage_laws_at_later_counts():
    """V.24(l): at every stage ending at a count ≥ N, L_c keeps D_{<L_c} ≤ c·N_{j+1}, so the guard's floor is the stage's
    floor at L_c (`Stage.size_floor(L_c)`: (l7) at a frontier ≤ L_c, else (l6) where the stage's size factor rises
    beyond L_c) and the stage law's expected size is at least it — at the exact and at the collision measure."""
    g = Grammar.from_text('S -> "a" S | "b" S | "c"')
    N, delta = 30, 0.05
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", StallWarning)
        p = FlatBase().build(g)
    guard = bases.stall_guard(p, N, delta)
    checked = 0
    for measure in ("exact", "collision"):
        sw = Sweep(p, budget=delta, measure=measure)
        for count in (N, 3 * N, 9 * N, 27 * N):
            st = sw.stage(count)
            assert st.last >= N
            f = st.size_floor(guard.size, guard.c)
            assert f.floor == pytest.approx(guard.floor, rel=1e-12) and f.clause in ("(l6)", "(l7)")
            assert st.expected_size >= guard.floor
            checked += 1
    assert checked >= 4


def test_the_size_floor_below_the_frontier_needs_a_size_factor_that_never_falls_from_there():
    """V.24(l), item (l6), asks that the stage's size factor be nondecreasing on the sizes from `L` on, the class beyond the
    table included: a stage whose factor falls there is refused, one whose factor falls below `L` alone is not."""
    stage = Sweep(FlatBase().build(Grammar.from_text('S -> "a" S | "b" S | "c"')), budget=0.05).stage(30)
    floor = stage.size_floor(3)
    assert floor.clause == "(l6)" and stage.frontier > 3

    def with_factor_moved(at, by):
        factor = stage.member.log_factor.copy()
        factor[at] += by
        return dataclasses.replace(stage, member=dataclasses.replace(stage.member, log_factor=factor))

    assert with_factor_moved(0, 5.0).size_floor(3) == floor  # size 1 above size 2
    for at in (3, 10, -1):  # a class that falls below the one before it
        with pytest.raises(Refused, match="not nondecreasing"):
            with_factor_moved(at, -5.0).size_floor(3)


def test_stall_guard_on_finite_and_bad_inputs():
    g = Grammar.from_text('S -> "a" | "b"')
    assert bases.stall_guard(g.unit_base(), draws=10) is None  # finite Der(s): V.24(l) reads a cyclic reach
    with pytest.raises(InvalidArgument):
        bases.stall_guard(branching().unit_base(), draws=0)
    with pytest.raises(InvalidArgument):  # δ + c ≥ 1 − 1/e
        bases.stall_guard(branching().unit_base(), 100, 0.01, 0.7)
    with pytest.raises(InvalidArgument):
        bases.stall_guard(branching().unit_base(), 100, 0.7)
    with pytest.raises(InvalidArgument):
        bases.stall_guard(branching().unit_base(), 100, 0.01, -0.1)


def test_stall_guard_warns_on_python():
    """Python 3.14 (418 rules), N = 10⁴, δ = 0.01: L_c = 21, m_P(L_c) ≈ 8.28e4, floor/L_c ≈ 1.94e3 (warns)."""
    g = _real("python")
    with pytest.warns(StallWarning, match=r"expected size at least 0\.492 \* m\(L\) = 4\.07e\+04 nodes"):
        p = g.flat_base()
    guard = bases.stall_guard(p)
    assert guard.size == 21
    assert guard.ratio == pytest.approx(1.94e3, rel=0.01)
    assert guard.mean_beyond == pytest.approx(8.28e4, rel=0.01)


@pytest.mark.slow
@pytest.mark.parametrize("name, ratio, warns", [("c", 8.0e4, True), ("java", 0.540, False), ("plsql", 9.61, False)])
def test_stall_guard_on_the_real_grammars(name, ratio, warns):
    """V.24(l)'s floor over L_c at N = 10⁴, δ = 0.01 (2026-10-19): C 8.0e4 (warns), Java 0.54, PL/SQL 9.6
    (no warning). On C and Java the flat base is refused, so the guard reads the flat law at the
    parameter the refusal names — the law the 2026-10-08 sweeps ran."""
    g = _real(name)
    try:
        x = flat.unit_parameter(g)
    except Unrepresentable as err:
        x = err.parameter
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        p = FlatBase(x).build(g)
    stalls = [w for w in caught if issubclass(w.category, StallWarning)]
    assert bool(stalls) == warns
    guard = bases.stall_guard(p)
    assert guard.resolved and guard.ratio == pytest.approx(ratio, rel=0.02)
