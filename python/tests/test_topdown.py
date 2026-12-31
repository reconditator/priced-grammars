"""The top-down draw: its door share vector, formed on request copy by copy, equals the materialised
skeleton's pricing (the oracle), and forgetting gives the base within every size; the truncation certificate of V.29."""

import math

import numpy as np
import pytest

from grammars import acyclic, branching, expression, mutual
from scfg import Grammar
from scfg.bases import FlatBase, UnitBase
from scfg.sweep import Sweep
from scfg.sweep.ramp import lambert_w_exp, log_kappa
from scfg.sweep.topdown import capped_convolution

SMALL = [branching, mutual, expression]


def _copies_by_class(st):
    """The oracle skeleton's copies grouped by class `(R, k)`: `{(R, k): [(p, kvec, m, P, Γ̄(·))]}`, with `Γ̄` per class."""
    pr, product = st.oracle()
    g = pr.grammar
    rows: dict = {}
    gbar: dict = {}
    for q in g.productions:
        origin = product.origin[q.key]
        if origin is None:
            continue
        R, k = product.rule_state[q.rule]
        kvec = tuple(product.rule_state[s][1] for s in q.refs)
        rows.setdefault((R, k), []).append((origin, kvec, pr.shares[q.key], pr.probabilities[q.key], pr.solved_charge_through[q.key]))
        gbar[(R, k)] = pr.solved_charge[q.rule]
    return rows, gbar, pr, product


@pytest.mark.parametrize("make", SMALL)
def test_lazily_installed_rows_equal_the_oracle_copy_for_copy(make):
    """On small grammars: for every class the oracle skeleton has, every copy's door share `m`, solved charge
    through `Γ̄(·)`, class solved charge `Γ̄` and output `P` formed on request equal the materialised pricing's."""
    sw = Sweep(make(), budget=0.3)
    st = sw.stage(sw.clock.end(1))
    tables = st.tables
    rows, gbar, pr, product = _copies_by_class(st)
    assert rows, "the oracle has classes"
    g = sw.grammar
    for (R, k), copies in rows.items():
        r = g.rule_positions[R]
        assert tables.copies(r, k) == len(copies)
        for (p, kvec, m, P, gbar_prod) in copies:
            v = tables.visit(r, k, p, kvec)
            assert v.solved_charge == pytest.approx(gbar[(R, k)], rel=1e-8)
            assert v.prod_solved_charge == pytest.approx(gbar_prod, rel=1e-8)
            assert v.m == pytest.approx(m, rel=1e-8)
            assert pytest.approx(P, rel=1e-8) == v.P and pytest.approx(v.mu, rel=1e-12) == v.P
    # the start row: shares and the fresh root's solved charge
    ks, q, gbar_star, m_star = tables.start_row(st.member)
    start = pr.grammar.rule(pr.grammar.start)
    assert gbar_star == pytest.approx(pr.solved_charge[pr.grammar.start], rel=1e-8)
    oracle_m = {product.start_state[p.key]: pr.shares[p.key] for p in start}
    assert all(m_star[i] == pytest.approx(oracle_m[int(k)], rel=1e-8) for i, k in enumerate(ks))


@pytest.mark.parametrize("make", SMALL)
def test_recorded_visits_match_the_oracle(make):
    sw = Sweep(make(), budget=0.3)
    st = sw.stage(sw.clock.end(1))
    rows, gbar, pr, product = _copies_by_class(st)
    rng = np.random.default_rng(4)
    for _ in range(20):
        d, visits = st.draw(rng, record=True)
        assert d.size == len(visits) and d.rule == sw.grammar.start
        for v in visits:
            copies = {(p, kvec): (m, P, gbar_prod) for p, kvec, m, P, gbar_prod in rows[(v.rule, v.k)]}
            m, P, gbar_prod = copies[(v.production, v.kvec)]
            assert v.m == pytest.approx(m, rel=1e-8) and pytest.approx(P, rel=1e-8) == v.P


@pytest.mark.parametrize("make", [branching, mutual])
def test_forgetting_gives_the_base_within_each_size(make):
    """Within a size the stage law drawn is the base's conditional (V.D12, V.30(c)): at the flat base every
    derivation of a size is equally likely, so the ranks of the draws of one size are uniform."""
    from scfg.enumeration import Canonical

    sw = Sweep(make(), budget=0.3, base=FlatBase())  # the flat base by name (the default is the unit base)
    st = sw.stage(sw.clock.end(1))
    c = Canonical(sw.grammar)
    rng = np.random.default_rng(7)
    by_size: dict = {}
    for _ in range(6000):
        d = st.draw(rng)
        by_size.setdefault(d.size, []).append(c.rank(d))
    # the size law matches the stage law
    law = st.size_law
    frontier = st.frontier
    total = sum(len(v) for v in by_size.values())
    for n, q in law.items():
        if q < 0.03:
            continue
        got = sum(len(v) for m, v in by_size.items() if (m >= frontier if n == frontier else m == n)) / total
        assert abs(got - q) < 5 * math.sqrt(q * (1 - q) / total)
    # within a size with several derivations: uniform over the ranks
    for n, ranks in by_size.items():
        d_n = c.count(n)
        if d_n < 2 or len(ranks) < 200:
            continue
        counts = np.bincount(ranks, minlength=d_n)
        expected = len(ranks) / d_n
        assert np.all(np.abs(counts - expected) < 5 * math.sqrt(expected) + 3)


def test_collision_route_draws_the_base_conditional_within_a_size():
    g = mutual()
    sw = Sweep(g, budget=0.3, base=UnitBase())
    assert sw.route == "collision"
    st = sw.stage(sw.clock.end(1))
    rows, gbar, pr, product = _copies_by_class(st)
    rng = np.random.default_rng(2)
    ds = [st.draw(rng) for _ in range(3000)]
    # P(τ | |τ| = 3) under the base against the frequencies among the draws of size 3
    base = sw.base
    three = [d for d in ds if d.size == 3]
    T = sw.tables
    p3 = T.mass(g.start)[3]
    seen: dict = {}
    for d in three:
        seen[d] = seen.get(d, 0) + 1
    for d, cnt in seen.items():
        prob = math.exp(sum(math.log(base.probabilities[n.production.key]) for n in d.nodes())) / p3
        assert abs(cnt / len(three) - prob) < 5 * math.sqrt(prob * (1 - prob) / len(three)) + 1e-3


def test_capped_convolution():
    la = np.array([-np.inf, *np.log([0.5, 0.3, 0.2])])  # classes 1, 2 and the bucket ≥ 3
    lb = np.array([-np.inf, *np.log([0.4, 0.4, 0.2])])
    out = np.exp(capped_convolution(la, lb))
    assert out[0] == 0 and out[1] == 0
    assert out[2] == pytest.approx(0.5 * 0.4)
    assert out[3] == pytest.approx(1 - 0.2)  # everything else sums to at least 3
    assert np.sum(out) == pytest.approx(1.0)


def test_lambert_w_exp():
    for t in (-30.0, -5.0, 0.0, 3.0, 50.0, 700.0):
        w = float(lambert_w_exp(np.array([t]))[0])
        assert abs((w + math.log(w) if w > 0 else -math.inf) - t) < 1e-9 or (t < -20 and abs(w - math.exp(t)) < 1e-12)


def test_certificate_is_the_formula_of_the_book():
    """V.29's truncation certificate: ln K = max(min(λ, ln κ_𝒥), history) and ln ς^c′ = ln(N−1) + ln K + ½ ln Σ_{n≥𝒥} S_n(2)."""
    sw = Sweep(branching(), budget=0.05)
    st = sw.stage(sw.clock.end(1))
    hist = tuple((s.member, s.draws) for s in sw._stages[:1])
    stal = sw._staleness(st.frontier, st.last, st.draws, hist)
    from scfg.sweep.ramp import solve_ramp

    ramp = solve_ramp(stal, st.strength)
    lk = log_kappa(ramp)
    assert 0 < lk < st.strength  # the sharp constant is far below e^λ here
    own = min(st.strength, lk)
    hist_term = max(m.log_max_density_ratio_from(st.frontier) for m, _ in hist)
    assert st.truncation.log_density_ratio == pytest.approx(max(own, hist_term), rel=1e-9)
    log_S2 = sw.tables.log_mass2_tail(sw.grammar.start, st.frontier)
    assert st.truncation.log_tail_staleness_bound == pytest.approx(
        math.log(st.last - 1) + st.truncation.log_density_ratio + 0.5 * log_S2, rel=1e-9)
    assert st.truncation.within


def test_class_tables_take_a_cut_base_at_its_frozen_charge():
    """A cut base is drawn top-down like every base: the tables lift its frozen charge by copying
    (V.30(a), (c): PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install, PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart), in logarithms; nothing is re-based."""
    from scfg.bases import DiversityBase
    from scfg.sweep.topdown import ClassTables as CT

    g = acyclic()
    p = DiversityBase().build(g)
    assert p.cut
    t = CT(p, Sweep(g, budget=0.5).tables, 3)
    assert t.frontier == 3 and np.allclose(t.log_gamma, p.charge.log)


@pytest.mark.parametrize("make", [branching, mutual])
def test_expected_size_is_the_mean_of_the_stage_law(make):
    """`Stage.expected_size` equals the materialised oracle's expected size less the fresh root, and the
    mean of the stage law's size law (classes below 𝒥 exactly, the saturated class by its mean)."""
    from scfg import systems

    sw = Sweep(make(), budget=0.3)
    for count in (1, 9, 25):
        st = sw.stage(count)
        pr = st.priced
        oracle = float(systems.expected_sizes(pr.grammar, pr.probabilities.array)[pr.grammar.start_index]) - 1.0
        assert st.expected_size == pytest.approx(oracle, rel=1e-6)
        assert st.expected_size >= float(np.sum(st.member.class_law * st.member.classes.sizes))


def test_order_two_tail_is_an_upper_bound_of_the_exact_tail():
    """On `S → a S | b S | c` at the flat base the size strata are geometric: `S_n(2) = (x²/C²)(2x²)^{n−1}`, so
    `Σ_{n≥𝒥} S_n(2)` has a closed form; the library's tail (the certificate's) must not fall below it,
    even where the remainder beyond the horizon is under the floats' rounding of `Y₂`."""
    from scfg import flat

    g = Grammar.from_text('S -> "a" S | "b" S | "c"')
    sw = Sweep(g, budget=0.05, eta=0.05)
    st = sw.stage(9)
    T, frontier = sw.tables, st.frontier
    x = flat.unit_parameter(g)
    C = math.exp(flat.log_counting_series(g, x)[0])
    r = 2 * x * x
    exact = (x * x / (C * C)) * r ** (frontier - 1) / (1 - r)
    lib = T.mass2_tail("S", frontier)
    assert lib >= exact * (1 - 1e-12) and lib <= exact * 1e3  # an upper bound, and not a loose one
    assert T.mass_tail("S", 1) >= 1.0 - 1e-12


def _tail_mean_decimal(terms, frontier):
    """`𝔼[n | n ≥ 𝒥]` from `(n, P(n))` pairs as Decimals: sums of positives only."""
    num = sum((n * p for n, p in terms if n >= frontier), start=__import__("decimal").Decimal(0))
    den = sum((p for n, p in terms if n >= frontier), start=__import__("decimal").Decimal(0))
    return float(num / den)


@pytest.mark.parametrize("frontier", [40, 125, 200])
def test_saturated_mean_size_is_read_off_the_tail_at_deep_frontiers(frontier):
    """`𝔼[|τ| | |τ| ≥ 𝒥]` at a frontier where `P(|τ| ≥ 𝒥)` is far below the floats' resolution of `𝔼|τ|`
    (`< 1e-20`): the class tables read it off the tail, never as `(𝔼|τ| − Σ_{n<𝒥} n p_n)/P(|τ| ≥ 𝒥)`
    (which returned `~1e31` at `𝒥 = 125`). Checked against the exact value on a linear reach
    (`S → a S | b S | c`: `𝒥 − 1 + 1/P(c)`) and a 50-digit sum on a branching one (`S → S S | a`:
    `P(|τ| = 2k−1) = C_{k−1} P(SS)^{k−1} P(a)^k`)."""
    import decimal

    from scfg.counting import SizeTables
    from scfg.sweep.topdown import ClassTables

    chain = Grammar.from_text('S -> "a" S | "b" S | "c"')
    for base in (FlatBase().build(chain), chain.import_probabilities({"S": [0.6, 0.05, 0.35]})):
        ct = ClassTables(base, SizeTables.of(base, frontier + 5), frontier)
        p_c = float(base.probabilities.array[2])
        assert ct.mean_size_saturated() == pytest.approx(frontier - 1 + 1 / p_c, rel=1e-6)

    tree = Grammar.from_text('S -> S S | "a"').import_probabilities({"S": [0.2, 0.8]})
    ct = ClassTables(tree, SizeTables.of(tree, frontier + 5), frontier)
    with decimal.localcontext() as c:
        c.prec = 50
        a, b = decimal.Decimal("0.2"), decimal.Decimal("0.8")
        terms, cat = [], decimal.Decimal(1)  # C_{k−1}
        for k in range(1, frontier + 2000):
            terms.append((2 * k - 1, cat * a ** (k - 1) * b ** k))
            cat = cat * 2 * (2 * k - 1) / (k + 1)
        exact = _tail_mean_decimal(terms, frontier)
    if frontier >= 125:  # the regime where the difference form failed
        assert math.exp(ct.log_mass[tree.grammar.start_index, frontier]) < 1e-12
    assert ct.mean_size_saturated() == pytest.approx(exact, rel=1e-6)
