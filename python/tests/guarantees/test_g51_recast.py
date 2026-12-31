"""G51 — RECAST: every caller's table read as a subcritical grammar, its size-tilted reading at a size target.

Guarantee G51 (quoted):

    "IMPORT reads a safe table — a strictly positive subcritical stochastic grammar, or a weighted grammar whose named
    law is — exactly as a share vector at any charge, and reads nothing else. RECAST takes any caller's grammar or
    weight file to a safe table: the rows of its size-tilted reading at a size target — the named law of the table, its
    dead rules and productions dropped, scaled by the one `x` below the radius of convergence of the table's size
    series whose expected size meets the target — a proper, strictly positive, subcritical stochastic grammar that
    IMPORT then reads exactly. Within each size every odds between derivations is the caller's, and across sizes the
    odds move by `x^{n−n′}` alone (the stays turned down where `x < 1` and up where `x > 1`, nothing else changed); it
    is the closest to the table in relative entropy among all probability laws on derivations of that expected size; a
    reading that kept the odds across sizes too would be the reading at `x = 1`, and an input that finishes almost
    surely at infinite expected size has no finite-mean law keeping every odds. At its own expected size a subcritical
    grammar is recast to itself (`x = 1`) and a supercritical one to its law conditioned on finishing (`x = 1`; …),
    with the finishing probability reported; a critical one, a supercritical one keeping a critical cyclic component
    under the start, and an unnormalisable table are recast below their radius of convergence at the target the caller
    names, by default the unit base's expected length. The report names `x`, the radius and the expected sizes before
    and after. Only a table under which nothing finishes cannot be recast (Part I, I.27, I.31, I.38)."

In the shape of recast and import, `recast` returns the reading's ROWS and a report — the adjusted table in the caller's
hands — and `import_probabilities` reads them exactly; the window at the caller's own odds (VII.52) takes the raw
table and hands back draws only. `read(g, table, ...)` below is recast then import, the pricing carrying the
recast report as `.imported`.

Clauses and checks:
  * the law conditioned on finishing is the x = 1 reading of a supercritical law (my own q and Q^) and equals
    `finishing.conditioned_law`; I.31's witness;
  * a critical law, and a supercritical one keeping a critical component, are recast below the radius of convergence
    at the unit base's expected size on the support; I.38's witness (target 5/3: x = 4/5, rows (1/5, 4/5), mean 2/5);
  * the size-tilted reading keeps every odds within a size and moves the odds across sizes by x^(n-n'), by the
    enumeration oracle, for random tables in both readings and two targets;
  * the window at the caller's own odds (VII.52) is the same law at every target; VII.52's witness masses;
  * the live preconditioned support: dead rules dropped; the one error, nothing finishes.
"""

import dataclasses
import math

import numpy as np
import oracle as O
import pytest
from reach_oracle import preorder, trees

import scfg
from grammars import branching
from scfg import finishing, size_tilted
from scfg.derivation import assemble
from scfg.draw import Drawer, own_odds_window


def rand_law_any(g, rng, sharp=0.6):
    P = np.empty(len(g.productions))
    for r in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == r)
        P[idx] = rng.dirichlet(np.full(len(idx), sharp))
    P = np.maximum(P, 1e-4)
    return P / np.bincount(g.prod_rule, P)[g.prod_rule]


def read(g, table, charge=None, target=None, reading="law"):
    """Recast then import: the pricing of the reading's rows, its `.imported` the recast report."""
    rows, rep = g.recast(table, target=target, reading=reading)
    priced = g.import_probabilities(rows, charge=charge)
    return dataclasses.replace(priced, imported=rep)


# ------------------------------------------------------------- critical and supercritical laws are read
def test_supercritical_laws_are_read_never_refused_at_every_charge(grammar):
    """A strictly positive supercritical law is read: at x = 1 (conditioned on finishing) when its conditioned law
    is subcritical, below the radius of convergence otherwise; the reading is subcritical and the pricing reproduces it."""
    g = grammar
    rng = np.random.default_rng(3400)
    for _ in range(300):
        Q = rand_law_any(g, rng)
        if O.rho(O.mean_matrix(g, Q)) > 1.05:
            break
    else:
        assert not any(kind == "branching" for _, kind in O.components(g))
        pytest.skip("no strictly positive supercritical law on this shape (acyclic or linear)")
    for gamma in (np.ones(len(Q)), 1.0 + g.cost, O.random_charge(g, rng, 1e-6, 1e6)):
        res = read(g, O.law_dict(g, Q), charge=gamma)
        rep = res.imported
        assert O.rho(O.mean_matrix(res.grammar, res.probabilities.array)) < 1
        assert rep.expected_size_before == math.inf
        assert rep.finishing_probability < 1 or rep.x < 1
        assert not rep.exact


def test_the_interface_selects_the_path():
    """Recast then import asks for a grammar; a draw given the caller's table asks for the window, hands back
    draws only and installs nothing. Import alone reads safe tables only."""
    g = branching()
    for law in ({"S": [0.6, 0.4]}, {"S": [0.5, 0.5]}):                             # supercritical, critical
        with pytest.raises(scfg.Refused, match="recast"):
            g.import_probabilities(law)
        rows, rep = g.recast(law)                                                   # the adjusted table, nothing installed
        assert not rep.exact and (rep.x < 1 or rep.finishing_probability < 1)
        assert rep.change and rep.expected_size_before == math.inf
        assert g.import_probabilities(rows).probabilities.array == pytest.approx(rows.array, abs=1e-10)
        window = Drawer.window_own_odds(g, law, 1, 5)                                 # draws only
        assert isinstance(window, Drawer) and window.kind == "mixture"
        with pytest.raises(AttributeError):
            _ = window.pricing
        assert window.law.pricing is None
    with pytest.raises(scfg.ScfgError):
        g.recast({"S": [0.6, 0.4]}, target="sometimes")


def test_witness_I38_the_critical_binary_grammar_read_below_its_radius():
    """S -> <S><S> | eps at (1/2, 1/2): critical, radius of convergence 1; at the target 5/3, x = 4/5, Z = 1/2,
    rows (1/5, 4/5), mean matrix 2/5, every derivation of a size still equally likely."""
    g = branching()
    res = read(g, {"S": [0.5, 0.5]}, target=5 / 3)
    rep = res.imported
    assert rep.x == pytest.approx(0.8, rel=1e-12)
    assert res.probabilities.array == pytest.approx([0.2, 0.8], abs=1e-12)
    assert rep.spectral_radius == pytest.approx(0.4, abs=1e-12)
    assert rep.expected_size == pytest.approx(5 / 3, rel=1e-12)
    assert rep.expected_size_before == math.inf and rep.finishing_probability == 1.0
    assert rep.radius == pytest.approx(1.0, abs=1e-9)
    assert rep.change == "stays turned down; odds within each size unchanged"
    # the default target is the unit base's expected length on the support (I.38(d))
    default = read(g, {"S": [0.5, 0.5]})
    assert default.imported.expected_size == pytest.approx(size_tilted.unit_expected_size(
        size_tilted.live_support(g, np.array([0.5, 0.5]))), rel=1e-10)
    assert default.imported.x < 1


def test_witness_I31_the_supercritical_law_at_x_one_is_its_law_conditioned_on_finishing():
    """s -> <s><s> | a at Q(stay) = 0.6: x = 1, Q_fin = (0.4, 0.6), q_s = 2/3, n̄ = 5, radius of convergence above one."""
    g = branching()
    res = read(g, {"S": [0.6, 0.4]})
    rep = res.imported
    q, Qh = finishing_mine(g, np.array([0.6, 0.4]))
    assert q[0] == pytest.approx(2 / 3, abs=1e-9) and np.allclose(Qh, [0.4, 0.6])
    assert rep.x == 1.0
    assert rep.finishing_probability == pytest.approx(2 / 3, abs=1e-12)
    assert res.probabilities.array == pytest.approx([0.4, 0.6], abs=1e-12)
    assert rep.expected_size == pytest.approx(5.0, rel=1e-10)
    assert rep.expected_size_before == math.inf
    assert rep.spectral_radius == pytest.approx(0.8, abs=1e-12)
    assert rep.radius > 1
    assert O.rel(res.shares.array, O.read_off(g, np.ones(2), np.array([0.4, 0.6]))) < 1e-8


def test_the_x_one_reading_of_a_supercritical_law_is_finishing_conditioned_law(grammar):
    """`finishing.conditioned_law` equals the x = 1 reading wherever that reading is taken."""
    g = grammar
    rng = np.random.default_rng(3450)
    hits = 0
    for _ in range(60):
        Q = rand_law_any(g, rng, sharp=0.8)
        res = read(g, O.law_dict(g, Q))
        if res.imported.x != 1.0:
            continue
        cond = finishing.conditioned_law(g, Q, finishing.failure_probabilities(g, Q))
        if len(res.grammar.productions) != len(g.productions):
            continue                                                      # a dead rule dropped: compared elsewhere
        rows, _ = g.recast(O.law_dict(g, Q))
        assert O.rel(rows.array, cond) < 1e-14                              # the reading itself
        assert O.rel(res.probabilities.array, cond) < 1e-9                  # and the pricing output reproduces it
        hits += 1
    assert hits > 0


def test_critical_laws_are_read_below_the_radius():
    """Critical: S -> S S | a at (1/2,1/2); S -> S S S | a at (1/3, 2/3); a two-rule mutual critical law; and I.31's
    s -> A | B with A critical under the start (q_s = 5/6, Q_fin keeps A's critical row). Each is read below its
    radius of convergence at the unit base's expected size, subcritical, with the radius at most one."""
    cases = [
        (branching(), {"S": [0.5, 0.5]}),
        (scfg.Grammar.from_text('S -> S S S | "a"'), {"S": [1 / 3, 2 / 3]}),
        (scfg.Grammar.from_text('A -> B B | "x"\nB -> A A | "y"'), {"A": [0.5, 0.5], "B": [0.5, 0.5]}),
        (scfg.Grammar.from_text('s -> A | B\nA -> A A | "a"\nB -> B B | "b"'),
         {"s": [0.5, 0.5], "A": [0.5, 0.5], "B": [0.6, 0.4]}),
    ]
    for g, law in cases:
        res = read(g, law)
        rep = res.imported
        assert rep.x < 1 and rep.radius <= 1 + 1e-9
        assert O.rho(O.mean_matrix(res.grammar, res.probabilities.array)) < 1
        assert rep.expected_size == pytest.approx(size_tilted.unit_expected_size(
            size_tilted.live_support(g, np.concatenate([law[r] for r in g.rules]))), rel=1e-9)
    rep = read(g, law).imported
    assert rep.finishing_probability == pytest.approx(5 / 6, abs=1e-6)


def test_a_named_target_is_met_and_the_range_is_checked():
    g = branching()
    for L in (1.2, 3.0, 40.0):
        res = read(g, {"S": [0.6, 0.4]}, target=L)
        assert res.imported.expected_size == pytest.approx(L, rel=1e-9)
    for bad in (1.0, 0.5, -1.0, math.inf):
        with pytest.raises(scfg.ScfgError):
            read(g, {"S": [0.6, 0.4]}, target=bad)
    finite = scfg.Grammar.from_text('S -> A | "b"\nA -> "a" "c" | B\nB -> "x"')  # sizes 1, 2, 3
    with pytest.raises(scfg.ScfgError):
        read(finite, {"S": [0.5, 0.5], "A": [0.5, 0.5], "B": [1.0]}, target=3.0)
    assert read(finite, {"S": [0.5, 0.5], "A": [0.5, 0.5], "B": [1.0]},
                                       target=2.5).imported.expected_size == pytest.approx(2.5, rel=1e-9)


def test_unknown_reading_is_an_error():
    with pytest.raises((scfg.ScfgError, ValueError)):
        read(branching(), {"S": [0.4, 0.6]}, reading="sometimes")


def test_malformed_laws_are_errors_not_silently_read():
    g = branching()
    for bad in ({"S": [0.4, 0.5]}, {"S": [-0.1, 1.1]}, {"S": [1.0]}, {"Nope": [0.4, 0.6]}):
        with pytest.raises(scfg.ScfgError):
            read(g, bad)
    with pytest.raises(scfg.ScfgError):
        read(g, {"S": [-1.0, 2.0]}, reading="weights")


# ------------------------------------------------------------------------- the readings of I.D16
def test_the_weights_and_frequencies_readings():
    """A weight file (row-normalised) is the law of its normalised rows; a weighted grammar (named rows)
    at x = 1 is its named law when that has finite expected size, else it is read below its radius of convergence."""
    g = branching()
    a = read(g, {"S": [2.0, 3.0]}, reading="frequencies")
    assert a.probabilities.array == pytest.approx([0.4, 0.6], abs=1e-12) and a.imported.x == 1.0
    # weights (w, v) multiply along a derivation: Z = w Z^2 + v; (0.2, 0.3): Z = (1 - sqrt(1 - 0.24))/0.4
    b = read(g, {"S": [0.2, 0.3]}, reading="weights")
    Z = (1 - math.sqrt(1 - 4 * 0.2 * 0.3)) / (2 * 0.2)
    assert b.imported.x == 1.0 and b.imported.finishing_probability is None
    assert b.probabilities.array == pytest.approx([0.2 * Z, 0.3 / Z], abs=1e-12)
    # (1, 1): no finite normaliser at x = 1 (radius of convergence 1/2): read below it
    c = read(g, {"S": [1.0, 1.0]}, reading="weights")
    assert c.imported.x < 0.5 and c.imported.radius == pytest.approx(0.5, abs=1e-9)
    assert c.imported.expected_size_before == math.inf


# ------------------------------------------------------- the live preconditioned support
def test_witness_a_dead_rule_by_weights():
    """s -> a | <R> at (1, 1), R -> b | <R> at (0, 1): Z_R = 0, R is dead, s -> <R> dropped; the reading is s -> a."""
    g = scfg.Grammar.from_text('s -> "a" | R\nR -> "b" | R')
    res = read(g, {"s": [1.0, 1.0], "R": [0.0, 1.0]}, reading="weights")
    rep = res.imported
    assert res.grammar.rules == ("s",) and res.probabilities.array == pytest.approx([1.0])
    assert rep.dead == ("R",) and ("s", 1) in rep.masked and "R" in rep.pruned
    assert rep.x == 1.0 and rep.radius == math.inf
    law = read(g, {"s": [0.5, 0.5], "R": [0.0, 1.0]})       # the same as a proper law: q_s = 1/2
    assert law.grammar.rules == ("s",) and law.imported.finishing_probability == pytest.approx(0.5)
    assert law.imported.dead == ("R",)


def test_witness_a_dead_rule_that_never_finishes():
    """s -> a | <R> at (1/2, 1/2), R -> <R><R> | b at (1, 0): R never finishes; the reading is s -> a, q_s = 1/2."""
    g = scfg.Grammar.from_text('s -> "a" | R\nR -> R R | "b"')
    res = read(g, {"s": [0.5, 0.5], "R": [1.0, 0.0]})
    rep = res.imported
    assert res.grammar.rules == ("s",) and res.probabilities.array == pytest.approx([1.0])
    assert rep.finishing_probability == pytest.approx(0.5, abs=1e-12)
    assert rep.dead == ("R",) and rep.x == 1.0 and rep.expected_size == pytest.approx(1.0)


def test_witness_reachability_is_read_on_the_support_not_the_skeleton():
    """The live preconditioned support, its first case: s -> a | <R> at weights (1, 0), R -> b | <R><R> at (1, 1): x_ω = ∞ on G_ω = {s -> a}."""
    g = scfg.Grammar.from_text('s -> "a" | R\nR -> "b" | R R')
    res = read(g, {"s": [1.0, 0.0], "R": [1.0, 1.0]}, reading="weights")
    assert res.grammar.rules == ("s",) and res.imported.radius == math.inf and res.imported.x == 1.0


def test_nothing_finishes_is_the_one_refusal():
    """Z_ω(s) = 0: S -> S S | a with weight zero on a — no derivation of positive weight from the start."""
    g = branching()
    for reading in ("law", "weights", "frequencies"):
        with pytest.raises(scfg.Refused, match="nothing finishes"):
            read(g, {"S": [1.0, 0.0]}, reading=reading)


# ----------------------------------------------- what is kept: the odds, by the enumeration oracle (I.38(b))
SHAPES = ("branching", "ternary", "mutual", "expression", "tangled")


def _table_product(g, omega, tree):
    """Π_τ ω over the nodes of `tree` (keys of `g`)."""
    pos = g.production_positions
    return float(np.prod([omega[pos[k]] for k in preorder(tree)]))


def _law_of(priced, tree):
    P = priced.probabilities.array
    pos = priced.grammar.production_positions
    return float(np.prod([P[pos[k]] for k in preorder(tree)]))


def _targets(g, omega):
    support = size_tilted.live_support(g, omega)
    least, largest = size_tilted.least_size(support), size_tilted.largest_size(support)
    top = min(largest, least + 6.0)
    return least + 0.3 * (top - least), least + 0.8 * (top - least)


@pytest.mark.parametrize("name", SHAPES)
@pytest.mark.parametrize("reading", ["law", "weights"])
def test_within_size_odds_are_the_callers_and_across_sizes_move_by_x(name, reading):
    import grammars
    g = getattr(grammars, name)()
    rng = np.random.default_rng(3800)
    for _ in range(3):
        omega = rand_law_any(g, rng, sharp=0.8) if reading == "law" else np.exp(rng.normal(0, 1, len(g.productions)))
        table = O.law_dict(g, omega)
        readings = [read(g, table, target=L, reading=reading) for L in _targets(g, omega)]
        for res in readings:
            assert res.grammar.rules == g.rules                               # strictly positive: G_ω = G
            x = res.imported.x
            pairs = [(t, n) for n in range(1, 7) for t in trees(g, g.start, n)][:400]
            ref, n_ref = pairs[0]
            for t, n in pairs[1:]:
                got = _law_of(res, t) / _law_of(res, ref)
                want = x ** (n - n_ref) * _table_product(g, omega, t) / _table_product(g, omega, ref)
                assert got == pytest.approx(want, rel=1e-10)
        # between the two targets, the odds within one size agree to 1e-10
        a, b = readings
        for n in range(1, 7):
            ts = trees(g, g.start, n)[:60]
            if len(ts) < 2:
                continue
            for t in ts[1:]:
                assert _law_of(a, t) / _law_of(a, ts[0]) == pytest.approx(_law_of(b, t) / _law_of(b, ts[0]), rel=1e-10)


def test_the_across_size_factor_on_the_witness():
    """At x = 4/5 on the critical binary witness, P_x(τ) = 2 (2/5)^|τ|: size 5 gets (4/5)^4 less against size 1
    than Q gives it."""
    g = branching()
    res = read(g, {"S": [0.5, 0.5]}, target=5 / 3)
    for n in (1, 3, 5, 7):
        for t in trees(g, g.start, n):
            assert _law_of(res, t) == pytest.approx(2 * 0.4 ** n, rel=1e-12)
    one, five = trees(g, g.start, 1)[0], trees(g, g.start, 5)[0]
    assert (_law_of(res, five) / _law_of(res, one)) / (0.5 ** 5 / 0.5) == pytest.approx(0.8 ** 4, rel=1e-12)


# ------------------------------------------------------------- the window at the caller's own odds (VII.52)
def _window_law(drawer, trees_in_window):
    g = drawer.pricing.grammar
    out = []
    for t in trees_in_window:
        d = assemble(g.productions, [g.production_positions[k] for k in preorder(t)])
        out.append(drawer.density(d) * _law_of(drawer.pricing, t))
    return np.array(out)


def test_witness_VII52_the_window_masses():
    """The critical binary witness at x = 4/5, window [1, 5] (cap 6): masses 8/11, 2/11, 1/22, 1/22."""
    g = branching()
    res = read(g, {"S": [0.5, 0.5]}, target=5 / 3)
    window = own_odds_window(res, 1, 5, x=res.imported.x)
    ts = [t for n in range(1, 6) for t in trees(g, g.start, n)]
    masses = _window_law(window, ts)
    assert sorted(masses.tolist(), reverse=True) == pytest.approx([8 / 11, 2 / 11, 1 / 22, 1 / 22], abs=1e-12)
    assert masses.sum() == pytest.approx(1.0, abs=1e-12)
    outside = Drawer.window_own_odds(g, {"S": [0.5, 0.5]}, 1, 5)          # the caller's entry: draws only
    start = outside.law.start_law()
    assert [start[k] for k in (1, 3, 5)] == pytest.approx([8 / 11, 2 / 11, 1 / 11], abs=1e-12)


@pytest.mark.parametrize("name", SHAPES)
def test_the_window_at_the_callers_own_odds_is_the_same_law_at_every_target(name):
    import grammars
    g = getattr(grammars, name)()
    rng = np.random.default_rng(3900)
    omega = rand_law_any(g, rng, sharp=0.8)
    table = O.law_dict(g, omega)
    least = size_tilted.least_size(size_tilted.live_support(g, omega))
    a, b = least, least + 4
    ts = [t for n in range(a, b + 1) for t in trees(g, g.start, n)]
    laws = []
    for L in _targets(g, omega):
        res = read(g, table, target=L)
        laws.append(_window_law(own_odds_window(res, a, b, x=res.imported.x), ts))
    want = np.array([_table_product(g, omega, t) for t in ts])
    want /= want.sum()
    for law in laws:
        assert law == pytest.approx(want, rel=1e-10, abs=1e-14)
    np.testing.assert_allclose(laws[0], laws[1], rtol=1e-10, atol=1e-14)
    # one size: the conditional law given the size, at every x
    top = max(n for n in range(a, b + 1) if trees(g, g.start, n))
    first = read(g, table, target=_targets(g, omega)[0])
    one = own_odds_window(first, top, top, x=first.imported.x)
    sized = list(trees(g, g.start, top))
    w = np.array([_table_product(g, omega, t) for t in sized])
    assert _window_law(one, sized) == pytest.approx(w / w.sum(), rel=1e-10, abs=1e-14)


# ------------------------------------------------------------------------- my own finishing probabilities
def finishing_mine(g, Q):
    """My own: least fixed point q of q_R = sum_p Q(p|R) prod_S q_S^{c_p(S)} (iteration from 0), and the
    conditioned law Q^(p|R) = Q(p|R) prod_S q_S^{c_p(S)} / q_R."""
    q = np.zeros(len(g.n))
    for _ in range(200000):
        prod = np.exp(g.C @ np.log(np.maximum(q, 1e-300)))
        prod = np.where(np.isfinite(prod), prod, 0.0)
        new = np.bincount(g.prod_rule, Q * prod, minlength=len(g.n))
        if np.max(np.abs(new - q)) < 1e-15:
            q = new
            break
        q = new
    prod = np.exp(g.C @ np.log(np.maximum(q, 1e-300)))
    Qh = Q * prod / q[g.prod_rule]
    return q, Qh


def test_the_x_one_reading_against_my_conditioned_law_on_random_supercritical_laws(grammar):
    """For random strictly positive laws: if Q is subcritical the reading is Q (x = 1, q_s = 1); if Q^ is
    subcritical the reading is Q^ at x = 1 (reporting q_s and the expected size under Q^); otherwise it is read
    below its radius of convergence."""
    g = grammar
    rng = np.random.default_rng(3500)
    n_ok = 0
    for _ in range(40):
        Q = rand_law_any(g, rng, sharp=0.8)
        rQ = O.rho(O.mean_matrix(g, Q))
        if abs(rQ - 1) < 1e-3:
            continue
        q, Qh = finishing_mine(g, Q)
        if not np.all(q > 1e-9):
            continue
        rQh = O.rho(O.mean_matrix(g, Qh))
        if abs(rQh - 1) < 1e-6:
            continue
        gamma = O.random_charge(g, rng)
        res = read(g, O.law_dict(g, Q), charge=gamma)
        if rQh < 1:
            assert res.imported.x == 1.0
            assert O.rel(res.probabilities.array, Qh) < 1e-6
            assert O.rel(res.shares.array, O.read_off(g, gamma, Qh)) < 1e-5
            assert res.imported.finishing_probability == pytest.approx(q[g.start_index], rel=1e-6)
            L = O.expected_charge_of_law(g, np.ones(len(Q)), Qh)
            assert res.imported.expected_size == pytest.approx(L[g.start_index], rel=1e-5)
            assert np.all(res.probabilities.array > 0)
            assert np.allclose(np.bincount(g.prod_rule, res.probabilities.array), 1.0)
            n_ok += 1
        else:
            assert res.imported.x < 1
        if rQ < 1:
            assert res.imported.exact and res.imported.finishing_probability == pytest.approx(1.0)
    assert n_ok > 0
