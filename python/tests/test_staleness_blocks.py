"""The sweep: the exact repeat measure at a block-uniform base (`sweep.staleness.BlockStaleness`), checked
against my own block-by-block sums on V.36's tie and against the uniform route where the base is uniform."""

import math
import warnings

import numpy as np
import pytest
from witnesses import W_V_36

import scfg
from scfg.bases import FlatBase
from scfg.counting import BlockTables
from scfg.errors import Refused
from scfg.sweep import Sweep
from scfg.sweep.staleness import BlockStaleness, UniformStaleness


@pytest.fixture(scope="module")
def tie_route():
    """A stage context on W-V.36 (`π_A = 0.3`, `a = 0.5`) with a two-stage history, read on the block route."""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RuntimeWarning)
        sw = Sweep(W_V_36.priced(), budget=0.3, measure="exact")
        sw.stage(25)
    history = tuple((s.member, s.draws) for s in sw._stages[:2])
    route = sw._staleness(6, sum(n for _, n in history) + 12, 12, history)  # N: every draw through the stage
    return sw, route, history


def _blocks(n, pi_a=W_V_36.PI_A, a=W_V_36.A):
    """My blocks of size `n` on the tie: `(count, mass of one derivation)`."""
    if n < 2:
        return []
    return [(1, W_V_36.a_size_stratum(n, pi_a, a)), (W_V_36.b_count(n), W_V_36.b_size_stratum(n, pi_a, a) / W_V_36.b_count(n))]


def _log_survival(route, history, n, m, own, log_ratio):
    """`ln[Π_i (1 − m ρ_i(n))^{n_i} (1 − m ρ(n))^{own}]`, each factor by `log1p`."""
    L = own * math.log1p(-m * math.exp(log_ratio))
    for mem, n_i in history:
        L += n_i * math.log1p(-m * math.exp(mem.log_ratio(np.array([n]))[0]))
    return L


def test_the_tie_is_read_on_the_block_route(tie_route):
    """`measure="exact"` at V.22's grammar at the tie (not uniform within its sizes) runs the block route."""
    sw, route, _ = tie_route
    assert sw.route == "exact" and sw.blocks is not None and isinstance(route, BlockStaleness)
    assert route.exact and route.staleness_cap == 1.0


def test_block_staleness_equals_my_sums(tie_route):
    """V.D14 at the tie: `ς_n = Σ_b (d_b π_b/p_n)[1 − Π_i(1 − π_b ρ_i)^{n_i}(1 − π_b ρ)^{n_j−1}]` per size, collected
    into classes (the saturated class the `P`-average), and the exact `rep(N; Q) = 1 − 𝔼U(N)/N` within the route's
    certified bracket; the class slopes by finite differences; the level is `−ln(1 − ς)`."""
    _, route, history = tie_route
    ctx = route.ctx
    k = len(ctx.classes.sizes)
    log_q = np.log(np.random.default_rng(3).dirichlet(np.ones(k)))
    s, ds = route.staleness(log_q)
    lr = ctx.candidate_log_ratio(log_q)
    mine = []
    EU = 0.0
    for n in range(1, ctx.horizon + 1):
        bl = _blocks(n)
        pn = sum(d * m for d, m in bl)
        mine.append(0.0 if not bl else
                    sum(d * m / pn * -math.expm1(_log_survival(route, history, n, m, ctx.draws - 1, lr[n - 1]))
                        for d, m in bl))
        EU += sum(d * -math.expm1(_log_survival(route, history, n, m, ctx.draws, lr[n - 1])) for d, m in bl)
    expected = ctx.ledger.collect(np.array(mine), np.zeros(ctx.horizon))[0]
    assert np.allclose(s, expected, rtol=1e-12, atol=1e-14)
    rep = route.repeat(log_q)
    assert rep.lower <= 1 - EU / ctx.N <= rep.value and rep.bracket < 1e-12
    assert rep.value <= rep.collision_bound  # V.31(c): the collision measure is never below the exact one
    phi, _ = route.level(log_q)
    assert np.allclose(phi, -np.log1p(-s), rtol=1e-12)
    q = np.exp(log_q)
    for c in range(k):
        q2 = q.copy()
        q2[c] += 1e-7
        assert (route.staleness(np.log(q2))[0][c] - s[c]) / 1e-7 == pytest.approx(ds[c], rel=1e-4)
    h = route.history_staleness()
    for n in (2, 3, 5, 9):
        pn = sum(d * m for d, m in _blocks(n))
        mine_h = sum(d * m / pn * -math.expm1(_log_survival(route, history, n, m, 0, 0.0)) for d, m in _blocks(n))
        assert h[n - 1] == pytest.approx(mine_h, rel=1e-12)


def test_block_route_is_the_uniform_route_at_a_uniform_base():
    """The one-block case: at a flat base the block route reads the same staleness, level, history staleness and
    repeat bracket as the uniform route."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    sw = Sweep(g, budget=0.05, base=FlatBase())
    for c in (3, 9, 25):
        sw.stage(c)
    history = tuple((s.member, s.draws) for s in sw._stages[:3])
    uni = sw._staleness(5, sum(n for _, n in history) + 45, 45, history)
    assert isinstance(uni, UniformStaleness)
    blocks = BlockTables(g, log_P=sw.tables.log_probabilities, horizon=4)
    blk = BlockStaleness(uni.ctx, blocks)
    log_q = np.log(np.random.default_rng(1).dirichlet(np.ones(len(uni.ctx.classes.sizes))))
    for a, b in zip(uni.staleness(log_q), blk.staleness(log_q)):
        assert np.allclose(a, b, rtol=1e-11, atol=1e-15)
    for a, b in zip(uni.level(log_q), blk.level(log_q)):
        assert np.allclose(a, b, rtol=1e-11, atol=1e-15)
    assert np.allclose(uni.history_staleness(), blk.history_staleness(), rtol=1e-11, atol=1e-15)
    ru, rb = uni.repeat(log_q), blk.repeat(log_q)
    assert rb.value == pytest.approx(ru.value, rel=1e-12) and rb.lower == pytest.approx(ru.lower, rel=1e-12)


def test_exact_measure_refused_where_the_size_strata_have_many_masses():
    """V.D13(c): the exact measure has a route at a uniform or block-uniform base only; the skewed chain (`n` masses at
    size `n`, growing with the size) is refused at construction at every cap (the probe runs to twice the cap), while
    the tie (two masses per size) is admitted at a cap of two."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    p = g.import_probabilities({"S": [0.6, 0.05, 0.35]})
    for cap in (8, 32, 100):
        with pytest.raises(Refused):
            Sweep(p, budget=0.1, measure="exact", max_blocks=cap)
    assert Sweep(W_V_36.priced(), budget=0.1, measure="exact", max_blocks=2).blocks is not None
    with pytest.raises(Refused):
        Sweep(W_V_36.priced(), budget=0.1, measure="exact", max_blocks=1)
