"""G51 — IMPORT: an outside table enters only by IMPORT's test, reading safe tables only, exactly.

Guarantee G51 (quoted):

    "IMPORT reads a safe table — a strictly positive subcritical stochastic grammar, or a weighted grammar whose
    named law is — exactly as a share vector at any charge, and reads nothing else."

IMPORT: Chapter 2, I.27 (the exact import), I.35 (a weighted grammar's named law); Chapter 1, I.D16 (the
readings). Recast and import are shaped so that the core never accepts an improper grammar. `import_probabilities` reads a
safe table exactly — a subcritical law whose every visited rule finishes, or a weighted grammar of finite total —
and refuses any other, the message saying to `recast` first and naming the window at the caller's own odds;
`test_g51_recast.py` covers RECAST and the window.

Clauses and checks (battery shapes at random charges 1e-3..1e3; "for every" on many seeded random laws):
  * exact import: a strictly positive subcritical law is read to the share vector of my own inverse formula; the
    pricing reproduces it; the report's expected size and spectral radius equal mine;
  * a table that is not safe is refused, naming recast and the window; import takes no target;
  * importing the recast rows reproduces the reading to 1e-10; import(recast(Q)) == import(Q) for a subcritical Q;
  * zero entries mask productions, unvisited rules are pruned and need no row;
  * no public callable takes probabilities except `import_probabilities`, `recast` (which
    hands rows back, installing nothing) and the window at the caller's own odds (draws only).
"""

import inspect
import math

import numpy as np
import oracle as O
import pytest

import scfg
from grammars import branching
from scfg import size_tilted


def rand_law_any(g, rng, sharp=0.6):
    P = np.empty(len(g.productions))
    for r in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == r)
        P[idx] = rng.dirichlet(np.full(len(idx), sharp))
    P = np.maximum(P, 1e-4)
    return P / np.bincount(g.prod_rule, P)[g.prod_rule]


# ------------------------------------------------------------------------------------ exact import
@pytest.mark.parametrize("seed", range(4))
def test_subcritical_law_is_imported_exactly_as_my_read_off(grammar, seed):
    g = grammar
    rng = np.random.default_rng(3000 + seed)
    Q = O.random_subcritical_law(g, rng, sharp=0.7)
    if Q is None:
        pytest.skip("no subcritical law found")
    gamma = O.random_charge(g, rng)
    res = g.import_probabilities(O.law_dict(g, Q), charge=gamma)
    m = O.read_off(g, gamma, Q)
    assert O.rel(res.shares.array, m) < 1e-7
    assert O.rel(res.probabilities.array, Q) < 1e-8                      # Q is the OUTPUT of the pricing
    assert O.rel(res.solved_charge.array, O.expected_charge_of_law(g, gamma, Q)) < 1e-7
    assert np.allclose(np.bincount(g.prod_rule, res.shares.array), g.n)
    rep = res.imported
    ones = np.ones(len(g.productions))
    L = O.expected_charge_of_law(g, ones, Q)                              # expected size from each rule
    assert rep.expected_size == pytest.approx(L[g.start_index], rel=1e-7)
    assert rep.spectral_radius == pytest.approx(O.rho(O.mean_matrix(g, Q)), abs=1e-9)
    assert rep.masked == () and rep.pruned == ()


def test_import_at_unit_step_and_proportional_charges(grammar):
    g = grammar
    rng = np.random.default_rng(3100)
    Q = O.random_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("no subcritical law found")
    law = O.law_dict(g, Q)
    for charge in (scfg.UnitCharge(), scfg.StepCharge(), np.exp(rng.normal(0, 3, len(Q)))):
        res = g.import_probabilities(law, charge=charge)
        assert O.rel(res.probabilities.array, Q) < 1e-8
    gamma = O.random_charge(g, rng)
    a = g.import_probabilities(law, charge=gamma).shares.array
    b = g.import_probabilities(law, charge=37.0 * gamma).shares.array
    assert O.rel(a, b) < 1e-8                                              # I.27(c)


def test_default_charge_is_the_step_charge(grammar):
    g = grammar
    rng = np.random.default_rng(3200)
    Q = O.random_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("no subcritical law found")
    a = g.import_probabilities(O.law_dict(g, Q)).shares.array
    assert O.rel(a, O.read_off(g, 1.0 + g.cost, Q)) < 1e-7


def test_equal_share_pricing_imports_as_all_ones(grammar):
    g = grammar
    P = g.price().probabilities.array
    assert np.allclose(g.import_probabilities(O.law_dict(g, P)).shares.array, 1.0, rtol=1e-7)


def test_the_imported_grammar_is_a_priced_grammar_that_samples(grammar):
    g = grammar
    rng = np.random.default_rng(3300)
    Q = O.random_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("no subcritical law found")
    res = g.import_probabilities(O.law_dict(g, Q))
    assert isinstance(res, scfg.PricedGrammar) and res.spectral_radius() < 1.0
    assert all(d.size >= 1 for d in res.sample(20, seed=1))



# ------------------------------------------------------------- import reads safe tables only, exactly
def test_a_table_that_is_not_safe_is_refused_naming_recast_and_the_window(grammar):
    """Supercritical, critical, or a visited rule that cannot finish: import refuses, saying to recast first and
    naming the window path; never a silent conversion."""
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
        with pytest.raises(scfg.Refused, match="recast") as err:
            g.import_probabilities(O.law_dict(g, Q), charge=gamma)
        assert "window_own_odds" in str(err.value)
        assert err.value.spectral_radius == pytest.approx(O.rho(O.mean_matrix(g, Q)), rel=1e-6)


def test_critical_and_dead_tables_are_refused_by_import():
    cases = [
        (branching(), {"S": [0.5, 0.5]}, "law"),
        (scfg.Grammar.from_text('s -> A | B\nA -> A A | "a"\nB -> B B | "b"'),
         {"s": [0.5, 0.5], "A": [0.5, 0.5], "B": [0.6, 0.4]}, "law"),
        (scfg.Grammar.from_text('s -> "a" | R\nR -> R R | "b"'), {"s": [0.5, 0.5], "R": [1.0, 0.0]}, "law"),
        (branching(), {"S": [1.0, 1.0]}, "weights"),
        (scfg.Grammar.from_text('s -> "a" | R\nR -> "b" | R'), {"s": [1.0, 1.0], "R": [0.0, 1.0]}, "weights"),
    ]
    for g, law, reading in cases:
        with pytest.raises(scfg.Refused, match="recast"):
            g.import_probabilities(law, reading=reading)


def test_import_takes_no_target():
    with pytest.raises(TypeError):
        branching().import_probabilities({"S": [0.4, 0.6]}, target=3.0)


def test_importing_the_recast_rows_reproduces_the_reading(grammar):
    """For random tables of any kind: `import(recast(Q))` reproduces the recast rows to 1e-10 on the support."""
    g = grammar
    rng = np.random.default_rng(3460)
    for _ in range(8):
        Q = rand_law_any(g, rng, sharp=0.8)
        rows, rep = g.recast(O.law_dict(g, Q))
        p = g.import_probabilities(rows)
        assert p.imported.residual < 1e-10
        kept = rows.array > 0
        assert np.max(np.abs(p.probabilities.array - rows.array[kept])) < 1e-10


def test_recast_of_a_subcritical_law_imports_as_the_law_itself(grammar):
    """`import(recast(Q)) == import(Q)` for a subcritical Q: the recast is exact (x = 1, nothing dropped)."""
    g = grammar
    rng = np.random.default_rng(3470)
    Q = O.random_subcritical_law(g, rng, sharp=0.7)
    if Q is None:
        pytest.skip("no subcritical law found")
    rows, rep = g.recast(O.law_dict(g, Q))
    assert rep.exact and rep.x == 1.0 and rep.change == size_tilted.EXACT
    a, b = g.import_probabilities(rows), g.import_probabilities(O.law_dict(g, Q))
    assert O.rel(a.shares.array, b.shares.array) < 1e-12
    assert O.rel(rows.array, Q) == 0


def test_the_readings_of_a_safe_table_import_exactly():
    """A weight file is the law of its normalised rows; a weighted grammar of finite total is its named law."""
    g = branching()
    a = g.import_probabilities({"S": [2.0, 3.0]}, reading="frequencies")
    assert a.probabilities.array == pytest.approx([0.4, 0.6], abs=1e-12)
    b = g.import_probabilities({"S": [0.2, 0.3]}, reading="weights")
    Z = (1 - math.sqrt(1 - 4 * 0.2 * 0.3)) / (2 * 0.2)
    assert b.probabilities.array == pytest.approx([0.2 * Z, 0.3 / Z], abs=1e-12)


def test_unknown_reading_and_malformed_laws_are_errors():
    g = branching()
    with pytest.raises((scfg.ScfgError, ValueError)):
        g.import_probabilities({"S": [0.4, 0.6]}, reading="sometimes")
    for bad in ({"S": [0.4, 0.5]}, {"S": [-0.1, 1.1]}, {"S": [1.0]}, {"Nope": [0.4, 0.6]}):
        with pytest.raises(scfg.ScfgError):
            g.import_probabilities(bad)
    with pytest.raises(scfg.ScfgError):
        g.import_probabilities({"S": [-1.0, 2.0]}, reading="weights")


# ------------------------------------------------------------------------- masks and orphans
def test_zero_entries_mask_productions_and_unvisited_rules_need_no_row():
    g = scfg.Grammar.from_text('S -> A | B\nA -> "a" | "a2"\nB -> "b"')
    res = g.import_probabilities({"S": [1.0, 0.0], "A": [0.3, 0.7]})        # B never visited: no row, pruned
    rep = res.imported
    assert ("S", 1) in rep.masked
    assert "B" in rep.pruned
    assert "B" not in res.grammar.rules
    assert res.probabilities.row("S") == pytest.approx([1.0])
    assert res.probabilities.row("A") == pytest.approx([0.3, 0.7])


def test_zero_entries_on_a_cyclic_skeleton_match_my_inverse_on_the_survivors():
    g = scfg.Grammar.from_text('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"')
    law = {"E": [0.2, 0.8], "T": [0.0, 0.6, 0.4]}                           # T -> ( E ) masked
    res = g.import_probabilities(law)
    h = res.grammar                                                         # the preconditioned support
    Qs = np.array([0.2, 0.8, 0.6, 0.4])
    assert h.n.tolist() == [2, 2]
    m = O.read_off(h, 1.0 + h.cost, Qs)                                # shares sum to the survivor count
    assert O.rel(res.shares.array, m) < 1e-8
    assert np.allclose(np.bincount(h.prod_rule, res.shares.array), h.n)
    assert O.rel(res.probabilities.array, Qs) < 1e-8
    assert res.imported.masked == (("T", 0),)


# ------------------------------------------------------------------------------- IMPORT alone
def test_import_is_the_only_public_door_for_probabilities():
    """No public callable of the package (L0) takes a probability row as an operation input except
    `Grammar.import_probabilities`. The parameter names of every public function and method are scanned."""
    suspicious = ("prob", "law", "weights", "rows", "distribution", "mixture")
    # IMPORT's test is how an outside table enters. RECAST takes the caller's table and hands back rows (the adjusted
    # table, installed only through IMPORT); the window at the caller's own odds (VII.52) takes the table, reads it
    # through recast and import, and hands back draws only: nothing installed, its pricing not offered. Also allowed: the one parameter that NAMES a
    # destination law by a property, read back by the chart (it reads off) with only shares installed
    # (a law named by a property enters by the chart; probabilities are output only and no operation
    # edits a probability row): the model average named by its mixture (VII.24(b)).
    allowed = {("Grammar", "import_probabilities"), ("Grammar", "recast"), (None, "recast"),
               ("Drawer", "window_own_odds"), (None, "union"), ("Union", "__init__")}
    offenders = []
    for name in scfg.__all__:
        obj = getattr(scfg, name)
        if not inspect.isclass(obj):
            candidates = [(None, name, obj)]
        else:
            candidates = [(name, mname, m) for mname, m in inspect.getmembers(obj, callable) if not mname.startswith("_")]
            candidates.append((name, "__init__", obj.__init__))
        for cls, mname, fn in candidates:
            if (cls, mname) in allowed:
                continue
            try:
                params = inspect.signature(fn).parameters
            except (TypeError, ValueError):
                continue
            for pname in params:
                if any(s in pname.lower() for s in suspicious):
                    offenders.append((cls, mname, pname))
    # PricedGrammar's constructor takes the solved output fields, and ImportReport's reports a result, by design;
    # anything else is an offender.
    offenders = [o for o in offenders if o[:2] not in (("PricedGrammar", "__init__"), ("ImportReport", "__init__"),
                                                     ("RecastReport", "__init__"))]
    assert offenders == []


def test_price_never_accepts_probabilities():
    g = branching()
    for kw in ({"probabilities": [0.4, 0.6]}, {"probs": {"S": [0.4, 0.6]}}, {"law": [0.4, 0.6]}):
        with pytest.raises(TypeError):
            g.price(**kw)



# --------------------------------------------------- IMPORT at a component-supplied charge (I.22, I.27)
def _cut_inverse(g, gamma, Q):
    """The chart of G_cut at a frozen charge (I.22) reading off, my own: with Mcut(R,S) = sum_p Q(p|R) Ccut_p(S)
    (references inside the component only), Γ̄^cut = (I - Mcut)^-1 d, Γ̄^cut(p) = gamma(p) + (Ccut Γ̄^cut)(p),
    m_p = n_R Q(p|R) Γ̄^cut(p) / Γ̄^cut(R)."""
    from test_g11_bottom_up import cut_matrix
    Cc, _ = cut_matrix(g)
    M = np.zeros((len(g.n), len(g.n)))
    np.add.at(M, g.prod_rule, Q[:, None] * Cc)
    d = np.bincount(g.prod_rule, Q * gamma, minlength=len(g.n))
    gbar_cut = np.linalg.solve(np.eye(len(g.n)) - M, d)
    return g.n[g.prod_rule] * Q * (gamma + Cc @ gbar_cut) / gbar_cut[g.prod_rule]


@pytest.mark.parametrize("family_name", ["below", "diversity"])
def test_import_at_a_component_supplied_charge(grammar, family_name):
    """A strictly positive subcritical law is imported at a component family's frozen charge as the share
    vector the cut chart reads off; the pricing at those shares draws exactly the law."""
    from test_g11_bottom_up import BelowCharge
    g = grammar
    rng = np.random.default_rng(3700)
    Q = O.random_subcritical_law(g, rng, sharp=0.7)
    if Q is None:
        pytest.skip("no subcritical law found")
    family = BelowCharge() if family_name == "below" else scfg.DiversityCharge()
    res = g.import_probabilities(O.law_dict(g, Q), charge=family)
    gamma = res.charge.array
    assert np.all(gamma > 0)
    assert O.rel(res.probabilities.array, Q) < 1e-7                        # Q is the output, on G
    assert O.rel(res.shares.array, _cut_inverse(g, gamma, Q)) < 1e-6        # I.22 inverse, my formula
    assert np.allclose(np.bincount(g.prod_rule, res.shares.array), g.n)
    again = g.price(charge=family, shares=res.shares.array)                  # and pricing at those shares
    assert O.rel(again.probabilities.array, Q) < 1e-6
