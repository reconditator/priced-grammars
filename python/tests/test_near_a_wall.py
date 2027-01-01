"""Readings within rounding of a wall, a pole or a critical law, and what each returns or refuses there.

- `solve_calculus.output_at` (I.12(a), (b)): the output's expected charge `(I − M)^{-1} d` is solved only on a
  certified `ρ(M) < 1`; within rounding of critical it raises the package's `Undecided` (a finite/infinite verdict
  the floats cannot certify), never a raw `numpy.linalg.LinAlgError` and never a number from a near-singular solve.
- `size_tilted.radius_bracket` (I.38): the radius of convergence `x_ω` is a certified bracket to a relative `1e-10`
  at a LINEAR wall (a pole) as at a branching one; `RecastReport.radius` inherits it (II.59(b), (c)(ii)'s W-II.20).
- `measure.counting_sequence.law_pressure`, `law_pressure_bracket`, `law_discovery_exponent`, `law_left_intercept`:
  the pressure objects of II.D8 read at a proper law (II.D8's last paragraph; Lean
  `PricedGrammars.Skeleton.pressure`, `PricedGrammars.Skeleton.discoveryExponent`,
  `PricedGrammars.Skeleton.leftTangentIntercept`), checked against the pricing-output readers where both apply
  and at a critical and a supercritical law (II.59(a), (d); Lean `PricedGrammars.Book.ChapterII.pressure_of_realRadius_eq_one`,
  `PricedGrammars.Book.ChapterII.strataSum_and_pressure_extinctionDualRows`).
- `tests/lean_index.py`: the Lean path is found, skipped with a reason, or the tests fail on a misconfigured path.
- `tests/guarantees/oracle.py::solve_fixed_point`: Newton from above converges where the undamped Newton diverged.

NOT CHECKED: II.59(a)'s "at least a positive multiple of `1 − β` on `[0, 1]`" is checked at three orders, not as a
constant over the interval; II.59(d) at the discovery exponent and `h_−` is checked through the readers' agreement
on `Q` and `Q_fin` at the tested shapes only.
"""

import importlib.util
import math
import os
import pathlib
import zlib

import lean_index
import numpy as np
import pytest
from witnesses import W_II_20, W_I_12_c_self_loop

import grammars as GR
import scfg
from scfg import charge, finishing, size_tilted, solve, solve_calculus
from scfg.errors import Undecided
from scfg.measure import counting_sequence as cs
from scfg.operator import global_system

HERE = pathlib.Path(__file__).resolve().parent

CHARGES = {"step": None, "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge()}


def radius(M):
    return float(np.max(np.abs(np.linalg.eigvals(M)))) if len(M) else 0.0


def mean_matrix(g, Q):
    M = np.zeros((len(g.rules), len(g.rules)))
    np.add.at(M, g.prod_rule, Q[:, None] * g.C)
    return M


def law_at_radius(g, target, seed=0):
    """A strictly positive proper law with `ρ(M_Q) = target` (random rows, the stays scaled by `e^t`, `t` bisected),
    or None when no draw reaches it (no branching component carries a law of radius at least one)."""
    rng = np.random.default_rng([seed, zlib.crc32(g.to_text().encode())])
    for _ in range(40):
        w = np.exp(rng.normal(0.0, 1.0, len(g.productions)))

        def law(t, w=w):
            x = w * np.where(g.stays, np.exp(t), 1.0)
            return x / np.bincount(g.prod_rule, x)[g.prod_rule]

        lo, hi = -40.0, 40.0
        if not radius(mean_matrix(g, law(lo))) < target < radius(mean_matrix(g, law(hi))):
            continue
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if radius(mean_matrix(g, law(mid))) < target else (lo, mid)
        return law(hi)
    return None


def read_off_at_scale(g, Q, s, gamma):
    """`m′(𝔰)_p = n_R Q(p|R) Γ̄^{γ,𝔰}_Q(p)/(𝔰 Γ̄^{γ,𝔰}_Q(R))` (I.D23), my own: `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)^{-1} d`."""
    M = mean_matrix(g, Q)
    y = np.linalg.solve(s * np.eye(len(g.rules)) - M, np.bincount(g.prod_rule, Q * gamma, minlength=len(g.rules)))
    work = Q * (gamma + g.C @ y)
    r = g.prod_rule
    return g.n[r] * work / np.bincount(r, work, minlength=len(g.rules))[r]


# ------------------------------------------------------------------------------------------------ output_at


@pytest.mark.parametrize("cname", CHARGES)
def test_output_at_a_critical_output_is_undecided_or_none_never_a_number(cname):
    """The case met: a critical law on `tangled`, read off at a share scale above one and priced back at the
    unnormalised shares `𝔰m′` (I.43(c)): the output is the critical law, `ρ(M) = 1` to rounding. Every reading is
    `Undecided` (float `ρ < 1`) or carries no expected charge (float `ρ ≥ 1`); none raises a raw numpy error and none
    returns a number from the near-singular solve."""
    g = GR.tangled()
    Q = law_at_radius(g, 1.0)
    assert Q is not None and radius(mean_matrix(g, Q)) == pytest.approx(1.0, abs=1e-12)
    gamma = np.asarray(charge.resolve(CHARGES[cname], g).values, dtype=float)
    outcomes = []
    for s in (1.001, 1.25, 1.5, 2.5, 4.0):
        sys_ = global_system(g, gamma, s * read_off_at_scale(g, Q, s, gamma))
        try:
            out = solve_calculus.output_at(sys_)
        except Undecided as e:
            assert e.spectral_radius is not None and abs(e.spectral_radius - 1.0) < 1e-12
            outcomes.append("undecided")
            continue
        assert out.spectral_radius == pytest.approx(1.0, abs=1e-12)
        assert out.spectral_radius >= 1.0 and out.accumulated is None
        outcomes.append("none")
    assert len(outcomes) == 5


def test_output_at_within_rounding_below_critical_raises_undecided():
    """I.12(c)'s self-loop `R → ⟨R⟩`, `m = 2`, read at a state `x` just below its fixed point `γ`: the row
    `2x/(γ + x)` is a few ulps below one, so `ρ(M) < 1` in floats but no certificate under outward rounding confirms
    it. `Undecided` (a `Refused`, an `ScfgError`), where the former code returned `1/(1 − ρ)`-sized garbage."""
    sys_ = W_I_12_c_self_loop.system(1.0)
    x = 1.0
    for _ in range(4):
        x = np.nextafter(x, 0.0)
    out_row = 2 * x / (1.0 + x)
    assert out_row < 1.0 and out_row > 1.0 - 1e-14
    with pytest.raises(Undecided) as info:
        solve_calculus.output_at(sys_, np.array([x]))
    assert isinstance(info.value, scfg.Refused) and info.value.spectral_radius == pytest.approx(out_row)
    # well below one the expected charge is solved: `x = γ/2` gives the row `2/3`, `Γ̄ = d/(1 − 2/3)`
    out = solve_calculus.output_at(sys_, np.array([0.5]))
    assert out.spectral_radius == pytest.approx(2 / 3) and out.accumulated[0] == pytest.approx(3 * (2 / 3) * 1.0)


# ------------------------------------------------------------------------------------------------ radius_bracket


@pytest.mark.parametrize(("ta", "tb"), [(W_II_20.THETA_A, W_II_20.THETA_B), (0.8, 0.3)])
def test_radius_bracket_at_a_linear_wall_meets_its_tolerance(ta, tb):
    """W-II.20 (every cyclic component linear, `x_P = 1/θ_A`, a pole): the certified bracket holds `1/θ_A` and has a
    relative width at most `1e-10`; `RecastReport.radius` (its lower end) is within `1e-10` of it (the margin mode
    of the counting series would stop a relative `≈ 1e-7` below)."""
    p = W_II_20.priced(ta, tb)
    g, P = p.grammar, p.probabilities.array
    b = size_tilted.radius_bracket(size_tilted.live_support(g, P))
    x = 1 / ta
    assert b.lo_certified and b.hi_certified
    assert b.lo <= x * (1 + 4e-16) and x <= b.hi * (1 + 4e-16)
    assert b.hi - b.lo <= 1e-10 * b.hi
    _, report = size_tilted.recast(g, P)
    assert report.radius == pytest.approx(x, rel=1e-10)


@pytest.mark.parametrize("cname", CHARGES)
@pytest.mark.parametrize("make", GR.BATTERY, ids=[f.__name__ for f in GR.BATTERY])
def test_radius_bracket_agrees_with_the_pressure_at_every_wall(make, cname):
    """II.59(b): `x_P = e^{−𝒫_P(1)}` at a safe pricing output, every shape of the battery (linear walls: `right_linear`,
    `left_linear`, `middle_linear`, `mutual_linear`, `unit_chain`; branching walls the rest; `acyclic` has `x_P = ∞`),
    three charges: the radius bracket's ends within a relative `1e-10` of the pressure's (an independent bisection,
    on the abscissa of the powered system)."""
    g = make()
    p = g.price(charge=CHARGES[cname])
    P = p.probabilities.array
    b = size_tilted.radius_bracket(size_tilted.live_support(g, P))
    pb = cs.law_pressure_bracket(g, P, 1.0)
    if math.isinf(pb.lo):
        assert math.isinf(b.lo)
        return
    x_lo, x_hi = math.exp(-pb.hi), math.exp(-pb.lo)
    assert b.lo <= x_hi * (1 + 1e-12) and x_lo <= b.hi * (1 + 1e-12)
    assert b.lo == pytest.approx(x_lo, rel=1e-10)


# ------------------------------------------------------------------------------------------------ the law readers


@pytest.mark.parametrize("make", [GR.branching, GR.right_linear, GR.chain, GR.tangled, GR.acyclic, GR.unit_chain],
                         ids=lambda f: f.__name__)
@pytest.mark.parametrize("cname", ["unit", "diversity"])
def test_law_readers_agree_with_the_pricing_output_readers(make, cname):
    """II.D8's last paragraph: at a pricing output the objects at `Q = P` are the objects above. The law readers,
    given the output's rows only, against `pressure`, `discovery_exponent` and `legendre_entropy_interval` at the
    priced grammar (β ∈ {0, 1/2, 1, 2}). The interval of the priced grammar holds for the exact output, so it also
    carries the width of the row bounds, which at a Diversity charge is that of the charge's own certified band."""
    g = make()
    p = g.price(charge=CHARGES[cname])
    P = p.probabilities.array
    for beta in (0.0, 0.5, 2.0):  # (`𝒫(1)` is read by the intercept's bracket below)
        a, b = cs.pressure(p, beta), cs.law_pressure(g, P, beta)
        assert a == b or a == pytest.approx(b, abs=1e-11)
    assert cs.law_discovery_exponent(g, P) == pytest.approx(cs.discovery_exponent(p), abs=1e-11)
    if not any(c.cyclic for c in g.condensation):
        with pytest.raises(scfg.Refused):
            cs.law_left_intercept(g, P)
        return
    steps = (1e-2,)  # one chord width (the default seven cost about 10 s a shape)
    h_law, h_priced = cs.law_left_intercept(g, P, steps=steps), cs.legendre_entropy_interval(p, 1.0, steps=steps)
    wide = 1e-8 if p.cut else 1e-10
    room = 1e-10  # a difference of two pressures over a chord of 1e-2 is a hundred times as coarse as a pressure
    assert h_priced.lower - room <= h_law.lower <= h_priced.lower + wide
    assert h_priced.upper - wide <= h_law.upper <= h_priced.upper + room
    assert h_law.pressure == pytest.approx(h_priced.pressure, abs=wide / 100)


BRANCHING = [GR.branching, GR.mutual, GR.chain, GR.tangled, GR.expression]


@pytest.mark.parametrize("make", BRANCHING, ids=lambda f: f.__name__)
def test_law_readers_at_a_critical_law(make):
    """II.59(a): a strictly positive critical law has `𝒫_Q(1) = 0`, `β*_Q = 1`, `𝒫_Q(β) > 0` below one (a positive
    multiple of `1 − β`, checked at three orders), and `h_−(Q) > 0`. The pressure agrees with the abscissa of the
    stratum series at `β ln Q` (`abscissa_bracket`, the route `test_g15_critical_pressure.py` reads)."""
    g = make()
    Q = law_at_radius(g, 1.0, seed=1)
    assert Q is not None
    at_one = cs.law_pressure_bracket(g, Q, 1.0)
    assert at_one.lo <= 1e-12 and at_one.hi >= -1e-12 and abs(at_one.value) < 1e-7
    assert cs.law_discovery_exponent(g, Q) == pytest.approx(1.0, abs=1e-7)
    for beta in (0.25, 0.5, 0.75):
        value = cs.law_pressure(g, Q, beta)
        assert value / (1 - beta) > 1e-3
        if beta == 0.5:
            route = cs.abscissa_bracket(g, beta * np.log(Q), np.ones(len(g.productions)), g.start_index)
            assert value == pytest.approx(route.value, abs=1e-12)
    assert cs.law_left_intercept(g, Q, steps=(2e-2,)).lower > 1e-4


@pytest.mark.parametrize("make", BRANCHING, ids=lambda f: f.__name__)
def test_law_readers_at_a_supercritical_law_are_its_conditioned_laws(make):
    """II.59(d): at `0 < q_s < 1`, `S^{Q,s}_n(β) = q_s^β S^{Q_fin,s}_n(β)`, so `Q` and `Q_fin` (I.31(a)) have the same
    pressure, discovery exponent and `h_−`; and `𝒫_Q(1) < 0` there (`Q_fin` is subcritical)."""
    g = make()
    Q = law_at_radius(g, 1.3, seed=2)
    assert Q is not None
    e = finishing.failure_probabilities(g, Q)
    q_s = 1 - e[g.start_index]
    assert 0 < q_s < 1
    Q_fin = finishing.conditioned_law(g, Q, e)
    for beta in (0.0, 0.5, 2.0):  # (`𝒫(1)` through the intercepts' brackets below)
        assert cs.law_pressure(g, Q, beta) == pytest.approx(cs.law_pressure(g, Q_fin, beta), abs=1e-9)
    assert cs.law_discovery_exponent(g, Q) == pytest.approx(cs.law_discovery_exponent(g, Q_fin), abs=1e-9)
    a, b = cs.law_left_intercept(g, Q, steps=(1e-2,)), cs.law_left_intercept(g, Q_fin, steps=(1e-2,))
    assert a.lower == pytest.approx(b.lower, abs=1e-8) and a.upper == pytest.approx(b.upper, abs=1e-8)
    assert a.pressure == pytest.approx(b.pressure, abs=1e-9) and a.pressure[1] < -1e-3


def test_law_readers_read_a_law_with_zeros_on_its_derivations_of_positive_probability():
    """II.D8 at a law with zero rows (Lean `PricedGrammars.Skeleton.strataSum`, its powers read with `0^0 = 1`,
    `0^β = 0` at `β > 0`): `S → ⟨S⟩⟨S⟩ | "a"` with the stay at zero. At `β = 0` the census of the grammar (`b = ln 2`
    per node: `Catalan(k) ≈ 4^k` derivations of `2k + 1` nodes); at `β > 0` one derivation of positive probability, so `𝒫_Q = −∞` and `β*_Q = 0`; `h_−` is
    refused (no cyclic component carries a derivation). A negative order is not read at a zero row."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    Q = np.array([0.0, 1.0])
    assert cs.law_pressure(g, Q, 0.0) == pytest.approx(math.log(2), abs=1e-10)
    assert cs.law_pressure(g, Q, 0.5) == -math.inf and cs.law_pressure(g, Q, 1.0) == -math.inf
    assert cs.law_discovery_exponent(g, Q) == 0.0
    with pytest.raises(scfg.Refused):
        cs.law_left_intercept(g, Q)
    with pytest.raises(scfg.InvalidArgument):
        cs.law_pressure(g, Q, -1.0)
    with pytest.raises(scfg.InvalidArgument):
        cs.law_pressure(g, np.array([0.5, 0.6]), 1.0)  # not a proper law


# ------------------------------------------------------------------------------------------------ the Lean path


def test_lean_path_rule(monkeypatch, tmp_path):
    """`lean_index.package_dir`: a set `PRICED_GRAMMARS` that is not the library FAILS (`LeanPathError`, an
    assertion); with it unset, the sibling checkout; else None,
    and the skip reason names the variable and the sibling path looked for."""
    fake = tmp_path / "pkg"
    (fake / "corpus").mkdir(parents=True)
    (fake / "corpus" / "tree_index.txt").write_text("", encoding="utf-8")
    monkeypatch.setattr(lean_index, "SIBLING", tmp_path / "absent")
    monkeypatch.setenv("PRICED_GRAMMARS", str(tmp_path / "nothing"))
    with pytest.raises(lean_index.LeanPathError):
        lean_index.package_dir()
    monkeypatch.setenv("PRICED_GRAMMARS", str(fake))
    assert lean_index.package_dir() == fake
    monkeypatch.delenv("PRICED_GRAMMARS")
    assert lean_index.package_dir() is None
    assert "PRICED_GRAMMARS" in lean_index.SKIP_REASON and "priced-grammars" in lean_index.SKIP_REASON
    with pytest.raises(pytest.skip.Exception, match="PRICED_GRAMMARS"):
        lean_index.tree_index_or_skip()


def test_the_citation_guard_runs_where_the_variable_names_the_lean():
    """Where `PRICED_GRAMMARS` is set, the citation guard runs: the index is found."""
    if not os.environ.get("PRICED_GRAMMARS"):
        pytest.skip("PRICED_GRAMMARS is not set: a fresh clone without the Lean")
    assert lean_index.tree_index() is not None


# ------------------------------------------------------------------------------------------------ the oracle


@pytest.mark.parametrize("seed", [3, 13, 42, 93, 140, 151])
def test_oracle_fixed_point_on_chain_at_spread_shares(seed):
    """`chain` at spread-3 shares and a log-uniform charge in `[1e-3, 1e3]` (perturbed by `1e-5`): seeds where the
    former undamped Newton diverged (residual `1e300`). Newton from above converges to a relative residual below
    `1e-14`, and agrees with the package's solve (`solve.solve_system`) to a relative `1e-8`: both are fixed points to
    rounding, and these systems are ill-conditioned (a tangent margin near zero amplifies a residual of `1e-15` to a
    difference of about `5e-10` at seed 13)."""
    spec = importlib.util.spec_from_file_location("guarantee_oracle", HERE / "guarantees" / "oracle.py")
    O = importlib.util.module_from_spec(spec)  # by its path: no guarantees directory on `sys.path` (a mixed run)
    spec.loader.exec_module(O)
    g = GR.chain()
    rng = np.random.default_rng(seed)
    m = O.random_shares(g, rng, 3.0)
    gamma = O.random_charge(g, rng) * np.exp(1e-5 * rng.standard_normal(len(g.productions)))
    x = O.solve_fixed_point(g, gamma, m)
    y, _, _ = solve.solve_system(global_system(g, gamma, m))
    assert np.max(np.abs(O.phi(g, gamma, m, x) - x) / x) < 1e-14
    assert np.allclose(x, y, rtol=1e-8, atol=0)
