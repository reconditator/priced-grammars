"""G61 -- the move from a law to the safe target RECAST names for it, per production and per rule (RECAST's report).

Guarantee G61 (quoted):

    "The divergence between two pricings on one skeleton is the visit-weighted sum of row divergences, each in
    pricing form, finite, …"

    "A strictly positive proper law `Q` read against a safe target `P` named for it — its law conditioned on finishing where that
    is subcritical, or its size-tilted reading at a size target — is priced, at the target's expected charges `Γ̄_P`, by
    unnormalised shares whose solved charge is the target's expected charge; the move per production from them to the
    target's shares is `n_R` times the difference of the two rows times the target's expected charge through the
    production over that of the rule, the excess `exc` of their share scale over one satisfies
    `exc ⊙ Γ̄_P = (M_Q − M_P) Γ̄_P + (d^γ_Q − d^γ_P)` (on one rule at the unit charge, the difference of the spectral
    radii), and a safe law read against itself moves nothing; the divergence of the target from the law is the target's
    visit-weighted sum of row divergences, finite with every term nonnegative, equal at the size-tilted reading at `x` to
    `n̄_Q(x) ln x − ln Z^x_s` (`Z^x_s` the size series of `Q` from the start at `x`, `n̄_Q(x)` the expected size of that
    reading), the closest-law total, and at the conditioned law to `−ln q_s`, `q_s` the probability that a derivation from
    the start finishes under `Q` (II.58). The report reads and installs nothing."

Chapter 9: II.58(a) the shares of `Q` at the target's expected charges `m^{Q|P}` price `Q` with fixed point `Γ̄_P`; the
target's shares `χ_γ^{-1}(P)`; the move per production; the excess per rule and its identity
`exc ⊙ Γ̄_P = (M_Q − M_P) Γ̄_P + (d^γ_Q − d^γ_P)`; `exc = ρ(M_Q) − ρ(M_P)` on one rule at the unit charge; a safe law read
against itself moves nothing; (b) the ledger `KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R(P ‖ Q)`, every term nonnegative, at the
recast law `n̄_Q(x) ln x − ln Z^x_s`, at the conditioned law `−ln q_s`; (c) the two witnesses. Lean:
`PricedGrammars.Book.ChapterII.lawFamily_target`, `PricedGrammars.Book.ChapterII.lawFamily_target_oneRule`,
`PricedGrammars.Book.ChapterII.lawFamily_target_self`,
`PricedGrammars.Book.ChapterII.treeDivergence_eq_sum_visits_rowKL_of_safe`,
`PricedGrammars.Book.ChapterII.treeDivergence_sizeTiltRows`,
`PricedGrammars.Book.ChapterII.treeDivergence_extinctionDualRows`,
`PricedGrammars.Book.ChapterII.witness_branchOrHalt_recast_target_shares`,
`PricedGrammars.Book.ChapterII.witness_branchOrHalt_conditioned_target_shares`. Public entry:
`RecastReport.move_to_target(charge)` on the report `recast` returns (a `TargetMove`).

Oracles (independent): the target's expected charges and read-off by my own dense solve (`oracle.py`); the pricing
fixed point at the unnormalised shares by my own Picard-then-Newton iteration from zero (`oracle.solve_fixed_point`);
my own mean matrices for the excess identity and the radii; my own visits `(I − M_Pᵀ)^{-1} 𝟙_s` and row divergences;
the ledger's two closed forms, from my own tree-system iteration for `Z^x_s` and my own finishing iteration for `q_s`
(neither reads the visits). Checked on every battery shape, at safe, critical and supercritical laws (the targets: the
law itself, the conditioned law, the recast law at the default and at a named size target), at four charges through
`charge.resolve`: the unit charge, the step charge, the Diversity family (read at its frozen values on the full
grammar: II.58 states no cut arm) and a random fixed charge.
"""

import dataclasses
import math

import numpy as np
import oracle as O
import pytest

import scfg
from grammars import branching
from scfg import charge as charges
from scfg import size_tilted

CHARGES = ("unit", "step", "diversity", "random")


def charge_spec(name, g, rng):
    return {"unit": scfg.UnitCharge(), "step": None, "diversity": scfg.DiversityCharge(),
            "random": O.random_charge(g, rng, 1e-2, 1e2)}[name]


def charge_values(spec, g):
    """The charge per production as `charge.resolve` reads it (the step charge `1 + cost` for None)."""
    return np.asarray(charges.resolve(spec, g).values, dtype=float)


# ---------------------------------------------------------------------------------------------- laws
def stays(g):
    """Productions referencing a rule of their own cyclic component."""
    comp = np.full(len(g.n), -1)
    for k, (c, kind) in enumerate(O.components(g)):
        if kind != "acyclic":
            comp[c] = k
    out = np.zeros(len(g.productions), dtype=bool)
    for p in range(len(g.productions)):
        R = g.prod_rule[p]
        out[p] = comp[R] >= 0 and bool(np.any(g.C[p][comp == comp[R]] > 0))
    return out


def law_at_radius(g, rng, radius, floor=0.05):
    """A strictly positive proper law with `ρ(M_Q) = radius`: random rows with the stays scaled by one factor,
    bisected (None when no factor reaches it: no branching component)."""
    base = np.maximum(rng.dirichlet(np.ones(len(g.productions))), floor)
    st = stays(g)

    def law(t):
        w = base * np.where(st, t, 1.0)
        return w / np.bincount(g.prod_rule, w)[g.prod_rule]

    lo, hi = 1e-8, 1e8
    if not O.rho(O.mean_matrix(g, law(lo))) < radius < O.rho(O.mean_matrix(g, law(hi))):
        return None
    for _ in range(300):
        mid = math.sqrt(lo * hi)
        lo, hi = (mid, hi) if O.rho(O.mean_matrix(g, law(mid))) < radius else (lo, mid)
    return law(math.sqrt(lo * hi))


def finishing_mine(g, Q):
    """My own `q` (least fixed point of `q_R = Σ_p Q(p|R) Π_S q_S^{c_p(S)}`, iterated from 0) and `Q_fin`."""
    q = np.zeros(len(g.n))
    for _ in range(200000):
        new = np.bincount(g.prod_rule, Q * np.prod(np.where(g.C > 0, q[None, :] ** g.C, 1.0), axis=1),
                          minlength=len(g.n))
        if np.max(np.abs(new - q)) < 1e-16:
            q = new
            break
        q = new
    Qf = Q * np.prod(np.where(g.C > 0, q[None, :] ** g.C, 1.0), axis=1) / q[g.prod_rule]
    return q, Qf


def Z_mine(g, Q, x):
    """My own least solution of `Z_R = Σ_p x Q(p|R) Π_S Z_S^{c_p(S)}` (iteration from 0, then Newton polish)."""
    Z = np.zeros(len(g.n))
    for _ in range(100000):
        new = np.bincount(g.prod_rule, x * Q * np.prod(np.where(g.C > 0, Z[None, :] ** g.C, 1.0), axis=1),
                          minlength=len(g.n))
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < 1e-15:
            return new
        Z = new
    return Z


def cases(g, rng):
    """(name, Q, target) on this shape: a safe law at its own size and at two named sizes; a critical law; two
    supercritical laws (one whose conditioned law is safe, one forced to the size tilt by a named target)."""
    out = []
    Q = O.random_subcritical_law(g, rng)
    out.append(("safe", Q, None))
    own = O.expected_charge_of_law(g, np.ones(len(Q)), Q)[g.start_index]
    for factor in (0.8, 1.25):
        out.append((f"safe at {factor} of its size", Q, own * factor))
    for radius, name in ((1.0, "critical"), (1.6, "supercritical")):
        Qc = law_at_radius(g, rng, radius)
        if Qc is not None:
            out.append((name, Qc, None))
    Qs = law_at_radius(g, rng, 1.2)
    if Qs is not None:
        out.append(("supercritical at a named size", Qs, 4.0))
    return out


def recast_or_none(g, Q, target):
    try:
        return size_tilted.recast(g, O.law_dict(g, Q), target=target)
    except (scfg.InvalidArgument, scfg.Unrepresentable):
        return None  # a named size outside the range of this law's sizes


# --------------------------------------------------------------------------------------- the witnesses
def test_witness_II58_c_i_the_recast_law():
    """II.58(c)(i): S → ⟨S⟩⟨S⟩ | ε at Q = (1/2, 1/2) against the recast law at x = 4/5, rows (1/5, 4/5), Γ̄_P = 5/3:
    m^{Q|P} = (13/5, 3/5) against χ^{-1}(P) = (26/25, 24/25), exc = 3/5 = 1 − 2/5, ledger (5/3)·KL_S = (5/3) ln(4/5) + ln 2."""
    g = branching()
    rows, rep = size_tilted.recast(g, {"S": [0.5, 0.5]}, target=5 / 3)
    assert rep.x == pytest.approx(0.8, rel=1e-12) and rows.array == pytest.approx([0.2, 0.8], abs=1e-12)
    mv = rep.move_to_target(scfg.UnitCharge())
    assert mv.expected_charge == pytest.approx([5 / 3], rel=1e-12)
    assert mv.shares_at_target == pytest.approx([13 / 5, 3 / 5], rel=1e-12)
    assert mv.target_shares == pytest.approx([26 / 25, 24 / 25], rel=1e-12)
    assert mv.move == pytest.approx([13 / 5 - 26 / 25, 3 / 5 - 24 / 25], rel=1e-12)
    assert mv.excess == pytest.approx([3 / 5], rel=1e-12)
    assert mv.excess[0] == pytest.approx(1.0 - 0.4, rel=1e-12)                    # ρ(M_Q) − ρ(M_P)
    assert mv.visits == pytest.approx([5 / 3], rel=1e-12)
    assert mv.divergence == pytest.approx(5 / 3 * math.log(4 / 5) + math.log(2), rel=1e-12)


def test_witness_II58_c_ii_the_conditioned_law():
    """II.58(c)(ii): at Q = (0.6, 0.4) against Q_fin = (0.4, 0.6), Γ̄_P = 5: m^{Q|P} = (66/25, 4/25) against
    (44/25, 6/25), exc = 2/5 = 1.2 − 0.8, ledger ln(3/2) = −ln q_s."""
    g = branching()
    rows, rep = size_tilted.recast(g, {"S": [0.6, 0.4]})
    assert rep.x == 1.0 and rows.array == pytest.approx([0.4, 0.6], abs=1e-12)
    mv = rep.move_to_target(scfg.UnitCharge())
    assert mv.expected_charge == pytest.approx([5.0], rel=1e-12)
    assert mv.shares_at_target == pytest.approx([66 / 25, 4 / 25], rel=1e-12)
    assert mv.target_shares == pytest.approx([44 / 25, 6 / 25], rel=1e-12)
    assert mv.excess == pytest.approx([2 / 5], rel=1e-12)
    assert mv.excess[0] == pytest.approx(1.2 - 0.8, rel=1e-12)
    assert mv.divergence == pytest.approx(math.log(3 / 2), rel=1e-12)
    assert mv.divergence == pytest.approx(-math.log(rep.finishing_probability), rel=1e-12)


# ------------------------------------------------------------------------------------- II.58(a) on the battery
def _check_move(g, Q, P, mv, gamma):
    """II.58(a) against my own arithmetic at one law, target and charge (support = the input grammar)."""
    r, n = g.prod_rule, g.n[g.prod_rule]
    assert np.array_equal(mv.kept, np.arange(len(g.productions)))
    assert O.rel(mv.charge, gamma) < 1e-15
    gbar = O.expected_charge_of_law(g, gamma, P)
    through = O.through_of(g, gamma, gbar)
    assert O.rel(mv.expected_charge, gbar) < 1e-9 and O.rel(mv.expected_charge_through, through) < 1e-9
    mine = n * Q * through / gbar[r]
    assert O.rel(mv.shares_at_target, mine) < 1e-9
    assert O.rel(mv.target_shares, O.read_off(g, gamma, P)) < 1e-9                    # χ_γ^{-1}(P), the chart's read-off
    scale = np.max(np.abs(mine))
    assert np.max(np.abs(mv.move - (mv.shares_at_target - mv.target_shares))) <= 1e-9 * scale
    assert np.max(np.abs(mv.move - n * (Q - P) * through / gbar[r])) <= 1e-9 * scale
    ms = np.bincount(r, mv.shares_at_target) / g.n                                     # ms_R(m^{Q|P})
    assert np.max(np.abs(mv.excess - (ms - 1))) <= 1e-9 * max(1.0, np.max(ms))
    d_Q, d_P = np.bincount(r, Q * gamma), np.bincount(r, P * gamma)
    rhs = (O.mean_matrix(g, Q) - O.mean_matrix(g, P)) @ gbar + (d_Q - d_P)          # the excess identity
    assert np.max(np.abs(mv.excess * gbar - rhs)) <= 1e-9 * np.max(gbar)
    # m^{Q|P} are unnormalised shares pricing Q with fixed point Γ̄_P (I.43(a) at y = Γ̄_P)
    assert np.all(mv.shares_at_target > 0)
    y = O.solve_fixed_point(g, gamma, mv.shares_at_target)
    assert O.rel(y, gbar) < 1e-8
    assert O.rel(O.output(g, gamma, mv.shares_at_target, y)[0], Q) < 1e-8


@pytest.mark.parametrize("cname", CHARGES)
def test_the_move_and_the_excess_on_every_shape(grammar, cname):
    """II.58(a) at every law kind this shape carries, against my own Γ̄_P, read-off, mean matrices and fixed point."""
    g = grammar
    rng = np.random.default_rng([5800, CHARGES.index(cname)])
    spec = charge_spec(cname, g, rng)
    gamma = charge_values(spec, g)
    seen = 0
    for name, Q, target in cases(g, rng):
        got = recast_or_none(g, Q, target)
        if got is None:
            continue
        rows, rep = got
        P = rows.array
        assert O.rho(O.mean_matrix(g, P)) < 1                                          # the target is safe
        _check_move(g, Q, P, rep.move_to_target(spec), gamma)
        seen += 1
    assert seen >= 2


def test_one_rule_at_the_unit_charge_the_excess_is_the_difference_of_radii(grammar):
    """II.58(a): on a one-rule grammar at the unit charge `exc = ρ(M_Q) − ρ(M_P)`, at every target."""
    g = grammar
    if len(g.rules) != 1:
        pytest.skip("II.58(a)'s last identity is stated on one-rule grammars")
    rng = np.random.default_rng(5810)
    for name, Q, target in cases(g, rng):
        got = recast_or_none(g, Q, target)
        if got is None:
            continue
        rows, rep = got
        mv = rep.move_to_target(scfg.UnitCharge())
        diff = O.rho(O.mean_matrix(g, Q)) - O.rho(O.mean_matrix(g, rows.array))
        assert mv.excess[0] == pytest.approx(diff, abs=1e-10), name


def test_a_safe_law_read_against_itself_moves_nothing(grammar):
    """II.58(a), last sentence: at a safe `Q` (x = 1, L its own size) the target is `Q`, every move is zero, every
    excess is zero, `m^{Q|P}` is `Q`'s own read-off, and the ledger is zero."""
    g = grammar
    rng = np.random.default_rng(5820)
    for cname in CHARGES:
        Q = O.random_subcritical_law(g, rng)
        rows, rep = size_tilted.recast(g, O.law_dict(g, Q))
        assert rep.x == 1.0 and rep.exact and O.rel(rows.array, Q) < 1e-15
        spec = charge_spec(cname, g, rng)
        mv = rep.move_to_target(spec)
        assert np.all(mv.move == 0) and np.all(mv.excess == 0) and np.all(mv.ledger == 0)
        assert O.rel(mv.shares_at_target, O.read_off(g, charge_values(spec, g), Q)) < 1e-9
        assert np.array_equal(mv.shares_at_target, mv.target_shares)


# -------------------------------------------------------------------------------------------- II.58(b)
def test_the_ledger_is_the_visit_weighted_sum_and_meets_both_closed_forms(grammar):
    """II.58(b): `KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R(P ‖ Q)`, each term nonnegative and finite; at the recast law it is
    `n̄_Q(x) ln x − ln Z^x_s` and at the conditioned law `−ln q_s` (my own Z and q; neither reads the visits)."""
    g = grammar
    rng = np.random.default_rng(5830)
    forms = set()
    for name, Q, target in cases(g, rng):
        got = recast_or_none(g, Q, target)
        if got is None:
            continue
        rows, rep = got
        P = rows.array
        mv = rep.move_to_target(None)
        e = np.zeros(len(g.n))
        e[g.start_index] = 1.0
        visits = np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, P).T, e)
        kl = np.bincount(g.prod_rule, P * (np.log(P) - np.log(Q)))
        assert O.rel(mv.visits, visits) < 1e-9
        assert np.max(np.abs(mv.row_divergence - kl)) < 1e-12
        assert np.all(mv.row_divergence >= 0) and np.all(mv.ledger >= 0) and np.all(np.isfinite(mv.ledger))
        assert mv.divergence == pytest.approx(float(visits @ kl), rel=1e-9, abs=1e-15)
        s = g.start_index
        if rep.x != 1.0:                                                                 # the recast law at x
            closed = rep.expected_size * math.log(rep.x) - math.log(Z_mine(g, Q, rep.x)[s])
            forms.add("recast")
        elif rep.finishing_probability < 1.0:                                            # the conditioned law
            q, Qf = finishing_mine(g, Q)
            assert O.rel(P, Qf) < 1e-9
            closed = -math.log(q[s])
            forms.add("conditioned")
        else:                                                                            # Q itself
            closed = 0.0
        assert mv.divergence == pytest.approx(closed, rel=1e-8, abs=1e-12), name
    assert "recast" in forms


# ------------------------------------------------------------------------------------- the boundary, refusals
def test_the_report_is_unchanged_and_nothing_is_installed():
    """`recast`'s report keeps its fields and printed form; `move_to_target` returns arrays and installs nothing."""
    g = branching()
    rows, rep = size_tilted.recast(g, {"S": [0.5, 0.5]}, target=5 / 3)
    names = [f.name for f in dataclasses.fields(rep)]
    assert names[:-1] == ["reading", "x", "expected_size_before", "expected_size", "finishing_probability",
                          "spectral_radius", "change", "masked", "pruned", "dead", "exact", "finishing_residual",
                          "row_error", "size_target", "radius_source"]
    assert "move_source" not in repr(rep)
    mv = rep.move_to_target(scfg.UnitCharge())
    assert isinstance(mv, size_tilted.TargetMove)
    for f in dataclasses.fields(mv):
        value = getattr(mv, f.name)
        assert isinstance(value, (np.ndarray, scfg.Grammar)), f.name
    assert not any(isinstance(getattr(mv, f.name), scfg.PricedGrammar) for f in dataclasses.fields(mv))


def test_the_weights_reading_and_a_report_without_a_law_are_refused():
    """II.58 reads a proper law: the "weights" reading carries none; a report built by hand carries no law."""
    g = branching()
    _, rep = size_tilted.recast(g, {"S": [2.0, 1.0]}, reading="weights")
    with pytest.raises(scfg.Refused, match="no law"):
        rep.move_to_target(scfg.UnitCharge())
    _, freq = size_tilted.recast(g, {"S": [2.0, 1.0]}, reading="frequencies")        # rows normalised: a law
    assert freq.move_to_target(scfg.UnitCharge()).excess.shape == (1,)
    bare = dataclasses.replace(rep, move_source=None)
    with pytest.raises(scfg.Refused, match="carries no law"):
        bare.move_to_target()


def test_a_law_with_mass_on_a_dead_rule_is_refused():
    """A production of positive probability whose child never finishes is dropped from the support: the law is not
    proper there, no admissible grammar carries it, and II.58 is refused rather than read on a renormalised row."""
    g = scfg.Grammar.from_text('S -> D | "a"\nD -> D "d" | "e"')
    rows, rep = size_tilted.recast(g, {"S": [0.3, 0.7], "D": [1.0, 0.0]})
    assert rep.dead == ("D",) and rows.array == pytest.approx([0.0, 1.0, 0.0, 0.0], abs=1e-15)
    with pytest.raises(scfg.Refused, match="not proper"):
        rep.move_to_target()
