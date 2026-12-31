"""G105 -- the limit laws of the critical and the supercritical phases at an irreducible mean matrix.

Guarantee G105 (quoted):

    "At an irreducible mean matrix the critical and supercritical phases have their limit laws
    on the grammar: the depth tail n·Q(a node at depth n) → v_R/B (I.49), … the size law `c_R n^{−3/2}` along the
    sizes that occur (I.51), Kesten's tree at the level of generations (I.52), Yaglom's law (I.53), … and the growth
    of a supercritical law's generations (I.55). With no irreducibility the same is read rule by rule: …"

The tests read the irreducible case; the reading rule by rule (I.59, I.54(g), I.55(g), I.62) is covered by the Lean
only, beyond the reducible witnesses of I.52 and I.55(b).

Chapter 3 and Appendix C: I.49(a)–(b); I.51(a)–(c); I.52(a)–(e) with W-I.52; I.53(a)–(d) with W-I.53(c); I.55(a)–(c) with W-I.55.
Lean: `PricedGrammars.Book.ChapterI.forall_mass_rowsLaw_eq_one_of_isIrreducible`,
`PricedGrammars.Book.ChapterI.tendsto_mul_tsum_lt_height_rowsLaw_and_derivPMF`,
`PricedGrammars.Book.ChapterI.strataSum_eq_ofReal_treeCoeff_offspringSystem`,
`PricedGrammars.Book.ChapterI.isEquivalent_toReal_strataSum_four_pi`, `PricedGrammars.Book.ChapterI.exists_strataSum_pos_and_succ_pos`,
`PricedGrammars.Book.ChapterI.tsum_derivMass_mul_prod_pow_derivCensus_and_height`,
`PricedGrammars.Book.ChapterI.witness_linearStay_mass_eq_zero`,
`PricedGrammars.Book.ChapterI.tendsto_cond_lt_height_dotProduct_div_critical`,
`PricedGrammars.Book.ChapterI.tendsto_cond_lt_height_derivCensus_div_of_isPrimitive`,
`PricedGrammars.Book.ChapterI.witness_alternatingPair_not_tendsto_cond_derivCensus`,
`PricedGrammars.Book.ChapterI.witness_twoCritical_not_isIrreducible`,
`PricedGrammars.Book.ChapterI.limitProcess_dotProduct_div_offspringSystem`,
`PricedGrammars.Book.ChapterI.limitProcess_dotProduct_div_pos_ae_eq_survival`,
`PricedGrammars.Book.ChapterI.witness_twoBranch_extra_fixedPoint`,
`PricedGrammars.Book.ChapterI.witness_twoBranch_limit_zero_beyond_finishing`. Public entry: `scfg.phases.critical_reading`,
`scfg.phases.supercritical_reading`, `scfg.phases.depth_tail`, `scfg.phases.generation_function`,
`scfg.phases.generation_law`, `scfg.phases.deep_generation_law`, `scfg.phases.deep_root_law`, `scfg.phases.yaglom_transform`;
`scfg.counting.SizeTables.of_law` (the strata).

A limit is checked by its finite form or by a rate, never asserted from one finite run: each convergence is read at
two depths, the error at the deeper one bounded and smaller by the factor the clause's rate gives. Oracles
(independent): Perron vectors and `B` from my own `numpy.linalg.eig`; the strata by my own power-series Picard
iteration (`moracle.size_strata`); the generations by my own simulation of the branching process
(`test_g105_phases.simulate`; Monte Carlo within 5 standard errors at the stated sample sizes); the law of a deep
generation of a one-rule law by my own truncated composition of its generating function (`pgf_power`); fixed points
of `T_Q` by `scipy.optimize.root` from random starts. Laws: critical and supercritical laws made on the battery shapes
by bisection (`test_g105_phases.critical_law`); the clauses read an irreducible mean matrix, which on the battery is
`branching`, `ternary`, `mutual`, `costs` and `epsilon` (the others are reducible, which this reader refuses). The battery has one
multi-rule primitive irreducible shape (`costs`) and no aperiodic one-rule shape, so two grammars are added for
coverage (`EXTRA`): VI.37(c)'s `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`, and `S → ⟨S⟩⟨S⟩ | ⟨S⟩ | e`.
NOT CHECKED: I.55(a) the almost-sure and `L²` convergence (only the mean and variance identities have a finite form here); I.52(b) at a supercritical law; I.53(a) the tail of a multi-rule law (only the transform); the classical forms I.52(f), I.55(d) beyond grammar laws.
"""

from __future__ import annotations

import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.optimize import root
from scipy.signal import fftconvolve
from test_g105_phases import critical_law, irreducible, simulate, supercritical_law, tree_step

import scfg
from grammars import BATTERY
from scfg import phases
from scfg.counting import SizeTables
from scfg.errors import Refused

EXTRA = {
    "VI.37(c)": 'A -> A B | B | "a"\nB -> A | "b"',
    "one rule, aperiodic": 'S -> S S | S | "e"',
}


IRREDUCIBLE = {f.__name__: f for f in BATTERY
               if irreducible(f()) and any(k == "branching" for _, k in O.components(f()))}


@pytest.fixture(params=[*IRREDUCIBLE, *EXTRA])
def shape(request):
    """An irreducible shape with a branching production: every battery shape whose skeleton is one cyclic component
    (the others are reducible, which this reader refuses), and the two added ones."""
    name = request.param
    return IRREDUCIBLE[name]() if name in IRREDUCIBLE else scfg.Grammar.from_text(EXTRA[name])


def perron(M):
    """`(ρ, u, v)` of an irreducible `M`, `Σ u = 1` and `u·v = 1` (my own eig; the normalisation the readings use)."""
    w, V = np.linalg.eig(M)
    i = int(np.argmax(w.real))
    v = np.abs(V[:, i].real)
    wl, U = np.linalg.eig(M.T)
    u = np.abs(U[:, int(np.argmax(wl.real))].real)
    u = u / u.sum()
    return w[i].real, u, v / (u @ v)


def half_variance(g, Q, u, v):
    cv = g.C @ v
    return 0.5 * float(np.sum(u[g.prod_rule] * Q * (cv**2 - g.C @ v**2)))


# ---------------------------------------------------------------------------------------------- I.49


def test_I49_the_depth_tail(shape):
    """I.49(a): every derivation finishes (`q ≡ 1` to 1e-7). I.49(b): `n·Q_R(a node at depth n) → v_R/B` at every rule —
    the relative error at `n = 2·10⁴` at most 1e-2 and at most a third of its value at `n = 2·10³` (the rate is
    `O(log n/n)`); `v_R/B` (the package's reading) is my own eig's."""
    Q = critical_law(shape)
    reading = phases.critical_reading(shape, Q)
    rho, u, v = perron(O.mean_matrix(shape, Q))
    assert rho == pytest.approx(1.0, abs=1e-12)
    assert np.allclose(reading.depth_tail_limit, v / half_variance(shape, Q, u, v), rtol=1e-8)
    assert np.all(phases.phase(shape, Q).finishing > 1 - 1e-7)
    tail = phases.depth_tail(shape, Q, 20_000)
    err = [np.max(np.abs(n * tail[n] / reading.depth_tail_limit - 1)) for n in (2_000, 20_000)]
    assert err[1] <= 1e-2 and err[1] <= err[0] / 3


def test_I49_the_design_witness():
    """I.49's Kind example (via I.53): `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)`: `u = v = 1`, `B = 1/2`, `n·Q(depth n) → 2`."""
    g = scfg.Grammar.from_text("S -> S S | ε")
    r = phases.critical_reading(g, np.array([0.5, 0.5]))
    assert r.B == 0.5 and r.depth_tail_limit[0] == 2.0
    assert 20_000 * phases.depth_tail(g, np.array([0.5, 0.5]), 20_000)[-1, 0] == pytest.approx(2.0, rel=1e-2)


# ---------------------------------------------------------------------------------------------- I.51


def test_I51_a_strata_as_coefficients(grammar):
    """I.51(a): the size strata `Q_R(|τ| = n)` are the coefficients of the least solution of `Y = z F_Q(Y)`: the package's
    `SizeTables.of_law` against my own Picard iteration on the power series, `n ≤ 14`, at a safe and (on a shape with a
    branching component) a critical law; at a supercritical law my Picard iteration against the enumerated derivations."""
    from test_g105_phases import laws_in_every_phase

    for name, Q in laws_in_every_phase(grammar, seed=8):
        strata = X.size_strata(grammar, Q, 1.0, 14)
        if name != "supercritical":
            tables = SizeTables.of_law(grammar, Q, horizon=14)
            for i, R in enumerate(grammar.rules):
                assert np.allclose(tables.mass(R)[1:15], strata[i, 1:15], rtol=1e-9, atol=1e-300)
        counts, sizes = X.all_derivations(grammar, grammar.start_index, 6, limit=60_000)
        with np.errstate(divide="ignore"):
            mass = np.exp(counts @ np.log(Q))
        for n in range(1, 7):
            assert strata[grammar.start_index, n] == pytest.approx(mass[sizes == n].sum(), rel=1e-12, abs=1e-300)


def aperiodic(strata) -> bool:
    return all(np.any((row[1:-1] > 0) & (row[2:] > 0)) for row in strata)


def test_I51_b_the_size_law(shape):
    """I.51(b): at an aperiodic irreducible critical law, `Q_R(|τ| = n) ~ v_R √(Σ_T u_T/(4πB)) n^{−3/2}` at every rule
    (`SizeTables.of_law` to `n = 2000`): the ratio within 5e-3 of one at `n = 2000` and closer than at `n = 250`;
    W-I.51(b): a periodic law (`S → ⟨S⟩⟨S⟩ | ε`) has zero mass at every even size, so the equivalence fails."""
    Q = critical_law(shape)
    strata = X.size_strata(shape, Q, 1.0, 12)
    if not aperiodic(strata):
        pytest.skip("a periodic law: (b) reads an aperiodic one (W-I.51(b) below)")
    reading = phases.critical_reading(shape, Q)
    _, u, v = perron(O.mean_matrix(shape, Q))
    c = v * math.sqrt(u.sum() / (4 * math.pi * half_variance(shape, Q, u, v)))
    assert np.allclose(reading.size_law_constant, c, rtol=1e-8)
    tables = SizeTables.of_law(shape, Q, horizon=2000)
    for i, R in enumerate(shape.rules):
        mass = tables.mass(R)
        err = [abs(mass[n] * n**1.5 / c[i] - 1) for n in (250, 2000)]
        assert err[1] <= 5e-3 and err[1] < err[0]


def test_I51_b_periodic_witness():
    """W-I.51(b): `Q(|τ| = n) = 0` at even `n` while the odd sizes carry the mass."""
    from witnesses import W_I_51_b as W

    g = W.grammar()
    strata = X.size_strata(g, W.LAW, 1.0, 40)[0]
    assert np.all(strata[2::2] == 0) and np.all(strata[1::2] > 0) and not aperiodic(strata[None, :])


def test_I51_c_aperiodicity_from_the_productions(grammar):
    """I.51(c): if every rule has a production of positive probability with no references and one with exactly one, two
    consecutive sizes carry positive mass from every rule (random strictly positive laws; my Picard strata)."""
    from test_g105_phases import positive_law

    refs = grammar.C.sum(axis=1)
    premise = all(np.any(refs[grammar.prod_rule == r] == 0) and np.any(refs[grammar.prod_rule == r] == 1)
                  for r in range(len(grammar.n)))
    if not premise:
        pytest.skip("the premise of (c) does not hold on this shape")
    for seed in range(3):
        Q = positive_law(grammar, np.random.default_rng(seed))
        horizon = 2 * len(grammar.n) + 4
        assert aperiodic(X.size_strata(grammar, Q, 1.0, horizon))
        tables = SizeTables.of_law(grammar, Q, horizon=horizon)  # and in the package's size tables
        assert aperiodic(np.array([tables.mass(R)[: horizon + 1] for R in grammar.rules]))


# ---------------------------------------------------------------------------------------------- I.52


def finite_runs(g, Q, R, n, rng, runs, supercritical):
    """Generation `n` of runs of the branching process; at a supercritical law each run is followed to extinction (a
    run past 300 individuals is counted as never finishing: the chance it would still die out is below
    `max_R q_R^300`), and only the extinct runs are kept, with weight one each (the finite derivations)."""
    out = []
    for _ in range(runs):
        if not supercritical:
            out.append(simulate(g, Q, R, n, rng)[n])
            continue
        Z = simulate(g, Q, R, n, rng, cap=300)
        if Z[-1, 0] < 0:
            out.append(None)
            continue
        rest = simulate_from(g, Q, Z[n], rng)
        out.append(Z[n] if rest else None)
    return out


def simulate_from(g, Q, Z, rng, cap=300):
    """Whether the process from the generation `Z` dies out (False past `cap` individuals)."""
    rows = [np.flatnonzero(g.prod_rule == r) for r in range(len(g.n))]
    while Z.sum():
        if Z.sum() > cap:
            return False
        nxt = np.zeros_like(Z)
        for S in np.flatnonzero(Z):
            counts = rng.multinomial(Z[S], Q[rows[S]])
            nxt += (counts[:, None] * g.C[rows[S]]).sum(axis=0).astype(np.int64)
        Z = nxt
    return True


def test_I52_a_the_generating_function_of_a_generation(grammar):
    """I.52(a): `Σ_{τ from R} Q(τ) Π_S s_S^{gen_n(τ)(S)} = (T_Q^n(s ⊙ q))_R` over the finite derivations, in every phase:
    against 3000 simulated runs (`n = 3`, random `s`; at a supercritical law the runs that never die out weigh zero);
    at `s = 0` it is the truncation identity `Q_R(height ≤ n) = T_Q^n(0)_R`."""
    from test_g105_phases import laws_in_every_phase

    rng = np.random.default_rng(52)
    R = grammar.start_index
    for name, Q in laws_in_every_phase(grammar, seed=9):
        s = rng.uniform(0.2, 1.0, len(grammar.n))
        F, comp = phases.generation_function(grammar, Q, 3, s)
        assert np.allclose(F + comp, 1.0)
        gens = finite_runs(grammar, Q, R, 3, rng, 3000, name == "supercritical")
        vals = np.array([0.0 if z is None else float(np.prod(s**z)) for z in gens])
        assert abs(vals.mean() - F[R]) <= 5 * vals.std(ddof=1) / math.sqrt(len(vals)) + 1e-12
        F0, _ = phases.generation_function(grammar, Q, 3, np.zeros(len(grammar.n)))
        y = np.zeros(len(grammar.n))
        for _ in range(3):
            y = tree_step(grammar, Q, y)
        assert np.allclose(F0, y, atol=1e-13)


def test_I52_b_the_branching_identity(grammar):
    """I.52(b): `Q_R(gen_k = j | a node at depth n)` is `Q_R(gen_k = j)(1 − Π_S (T_Q^{n−k}(0))_S^{j_S}) / Q_R(depth n)`:
    `deep_generation_law` (`k = 1`, `n = 3`) against 4000 simulated runs of a safe and a critical law, frequency of each
    `j` among the runs alive at depth 3 within 5 SE."""
    from test_g105_phases import laws_in_every_phase

    rng = np.random.default_rng(520)
    R = grammar.start_index
    for name, Q in laws_in_every_phase(grammar, seed=10):
        if name == "supercritical":
            continue
        if phases.depth_tail(grammar, Q, 3)[3, R] == 0:
            with pytest.raises(Refused):
                phases.deep_generation_law(grammar, Q, R, 1, 3)
            continue
        law = phases.deep_generation_law(grammar, Q, R, 1, 3)
        assert sum(law.values()) == pytest.approx(1.0, abs=1e-9)
        runs = [simulate(grammar, Q, R, 3, rng) for _ in range(4000)]
        alive = [z for z in runs if z[3].sum() > 0]
        if len(alive) < 200:
            continue
        for j, p in law.items():
            f = np.mean([tuple(z[1]) == j for z in alive])
            assert abs(f - p) <= 5 * math.sqrt(max(p * (1 - p), 1e-4) / len(alive))


def test_I52_c_the_perron_weights_are_a_law(grammar):
    """I.52(c): at a law with `q ≡ 1` and a non-negative `v` with `M_Q v = v` (a critical law, reducible ones included):
    `Σ_j ⟨j, v⟩ Q_R(gen_k = j) = v_R` at every rule, `k = 1, 2` (the law of `gen_k` enumerated exactly)."""
    from test_g105_phases import has_branching

    if not has_branching(grammar):
        pytest.skip("no critical law on this shape (I.42(c))")
    Q = critical_law(grammar)
    w, V = np.linalg.eig(O.mean_matrix(grammar, Q))
    v = V[:, int(np.argmin(np.abs(w - 1)))].real
    v = v * np.sign(v[np.argmax(np.abs(v))])
    if np.any(v < -1e-9):
        pytest.skip("no non-negative right vector at one in floats")
    v = np.clip(v, 0, None)
    for R in range(len(grammar.n)):
        for k in (1, 2):
            law = phases.generation_law(grammar, Q, R, k)
            assert sum(p * float(np.dot(j, v)) for j, p in law.items()) == pytest.approx(v[R], rel=1e-6, abs=1e-9)


def total_variation(a: dict, b: dict) -> float:
    return 0.5 * sum(abs(a.get(j, 0.0) - b.get(j, 0.0)) for j in set(a) | set(b))


def test_I52_d_kestens_limit(shape):
    """I.52(d): `Q_R(gen_k = j | a node at depth n) → ⟨j, v⟩ Q_R(gen_k = j)/v_R` in total variation (`k = 1, 2`): the
    distance at `n = 3000` at most 5e-3 and below a quarter of its value at `n = 300` (the shifted survival ratio
    converges at `O(1/n)`)."""
    Q = critical_law(shape)
    r = phases.critical_reading(shape, Q)
    for R in range(len(shape.n)):
        for k in (1, 2):
            law = phases.generation_law(shape, Q, R, k)
            limit = {j: float(np.dot(j, r.v)) * p / r.v[R] for j, p in law.items()}
            tv = [total_variation(phases.deep_generation_law(shape, Q, R, k, n), limit) for n in (300, 3000)]
            assert tv[1] <= 5e-3 and tv[1] <= max(tv[0] / 4, 1e-12)  # exact already at a one-rule binary law


def read_off_at_scale(g, Q, gamma, scale):
    """I.D23's read-off `n_R Q(p|R) Γ̄^{γ,𝔰}(p) / (𝔰 Γ̄^{γ,𝔰}(R))`, my own resolvent."""
    M = O.mean_matrix(g, Q)
    d = np.bincount(g.prod_rule, Q * gamma, minlength=len(g.n))
    y = np.linalg.solve(scale * np.eye(len(g.n)) - M, d)
    return g.n[g.prod_rule] * Q * (gamma + g.C @ y) / (scale * y[g.prod_rule])


def test_I52_e_the_root(shape):
    """I.52(e): given a node at depth `n + 1` the root's production tends to `Q(p|R) Σ_S c_p(S) v_S/v_R` (total
    variation per rule at `n = 3000` at most 5e-3, below a quarter of its value at `n = 300`); `n_R` times that law is the
    limit of the read-off `m′(𝔰)` as `𝔰 ↓ 1` at every positive charge (the unit charge and a random one: the gap at
    `𝔰 = 1 + 10⁻⁵` below a twentieth of the gap at `𝔰 = 1 + 10⁻³`, and below 1e-3)."""
    Q = critical_law(shape)
    r = phases.critical_reading(shape, Q)
    cv = shape.C @ r.v
    assert np.allclose(r.deep_root_limit, Q * cv / r.v[shape.prod_rule])
    rule = shape.prod_rule
    for_n = [phases.deep_root_law(shape, Q, n) for n in (300, 3000)]
    tv = [0.5 * np.bincount(rule, np.abs(law - r.deep_root_limit)).max() for law in for_n]
    assert tv[1] <= 5e-3 and tv[1] <= max(tv[0] / 4, 1e-12)  # exact already at a one-rule binary law
    for gamma in (np.ones(len(Q)), np.random.default_rng(3).uniform(0.2, 5, len(Q))):
        gap = [np.max(np.abs(read_off_at_scale(shape, Q, gamma, 1 + h) - shape.n[rule] * r.deep_root_limit))
               for h in (1e-3, 1e-5)]
        assert gap[1] <= 1e-3 and gap[1] <= gap[0] / 20


def test_I52_witnesses():
    """W-I.52 (reducible, two critical components): the critical reading is refused; given a node at depth `n` the root
    applies `s → ⟨A⟩` with probability tending to `2/3` (within 1e-3 at `n = 4000`); (e)'s law at `s → ⟨A⟩` is `1/2` at
    `v = 𝟙` and `2/3` at `v = (3/2, 2, 1)`, both right vectors at one; the read-off at `s` is `(1, 1)` at the unit charge
    at every `𝔰 > 1`, and its limit at `s → ⟨A⟩` is `4/3` at a charge with `d(A) = 2 d(B)`. The Kind witness
    `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)`: the deep root tends to `(1, 0)`."""
    from witnesses import W_I_52 as W

    g = W.grammar()
    Q = W.LAW
    with pytest.raises(Refused):
        phases.critical_reading(g, Q)
    M = O.mean_matrix(g, Q)
    assert O.rho(M) == pytest.approx(1.0) and np.allclose(M @ W.V_ONE, W.V_ONE) and np.allclose(M @ W.V_DEEP, W.V_DEEP)
    assert phases.deep_root_law(g, Q, 4000)[0] == pytest.approx(W.DEEP_ROOT_A, abs=1e-3)
    for v, want in ((W.V_ONE, 0.5), (W.V_DEEP, 2 / 3)):
        assert Q[0] * (g.C[0] @ v) / v[0] == pytest.approx(want)
    for scale in (1.5, 1.01, 1.0001):
        assert np.allclose(read_off_at_scale(g, Q, np.ones(len(Q)), scale)[:2], 1.0)
    gamma = np.array([1.0, 1.0, 2.0, 2.0, 1.0, 1.0])  # d(A) = 2 = 2 d(B)
    assert read_off_at_scale(g, Q, gamma, 1 + 1e-8)[0] == pytest.approx(4 / 3, abs=1e-6)
    kind = scfg.Grammar.from_text("S -> S S | ε")
    assert np.allclose(phases.deep_root_law(kind, np.array([0.5, 0.5]), 4000), [1.0, 0.0], atol=1e-3)


# ---------------------------------------------------------------------------------------------- I.53


def pgf_power(Q_by_degree, n, K):
    """The law of `Z_n` of a one-rule process (offspring law `Q_by_degree[d] = P(ξ = d)`), truncated at `K`: the
    composition `f(f(…f(s)))` of its generating function, coefficient arrays, my own (FFT products)."""
    g = np.zeros(K + 1)
    g[1] = 1.0
    for _ in range(n):
        out = np.zeros(K + 1)
        power = np.zeros(K + 1)
        power[0] = 1.0
        for d, p in enumerate(Q_by_degree):
            if d:
                power = np.clip(fftconvolve(power, g)[: K + 1], 0, None)
            out += p * power
        g = out
    return g


def test_I53_a_the_perron_projection(shape):
    """I.53(a): given a node at depth `n`, the Laplace transform of `⟨gen_n, v⟩/n` tends to `1/(1 + tB)` at every rule
    (`t = 0.5, 1, 2`; the gap at `n = 4000` at most 3e-3 and below a quarter of its value at `n = 400`); and on a
    one-rule law the tail `Q(⟨gen_n, v⟩ > x n | a node at depth n) → e^{−x/B}` (`x = B, 2B`; my composition of the
    generating function: the gap at `n = 400` at most 1e-2 and below half its value at `n = 100`)."""
    Q = critical_law(shape)
    r = phases.critical_reading(shape, Q)
    for t in (0.5, 1.0, 2.0):
        gap = [np.max(np.abs(phases.yaglom_transform(shape, Q, n, t, r.v) - 1 / (1 + t * r.B))) for n in (400, 4000)]
        assert gap[1] <= 3e-3 and gap[1] <= gap[0] / 4
    if len(shape.n) == 1:
        degrees = shape.C[:, 0].astype(int)
        by_degree = np.bincount(degrees, Q, minlength=degrees.max() + 1)
        for x in (r.B, 2 * r.B):
            gap = []
            for n in (100, 400):
                law = pgf_power(by_degree, n, int(25 * r.B * n / r.v[0]) + 10)  # beyond: below e^{-25}
                alive = 1 - law[0]
                above = law[np.arange(len(law)) * r.v[0] > x * n].sum() / alive
                gap.append(abs(above - math.exp(-x / r.B)))
            assert gap[1] <= 1e-2 and gap[1] <= gap[0] / 2


def primitive(g, Q):
    A = (O.mean_matrix(g, Q) > 0).astype(float)
    return bool(np.all(np.linalg.matrix_power(A, len(g.n) ** 2 + 1) > 0))


def test_I53_b_every_weighting_at_a_primitive_mean_matrix(shape):
    """I.53(b): at a primitive `M_Q`, for every non-negative weighting `w` (random ones and the axes) the transform of
    `⟨gen_n, w⟩/n` given a node at depth `n` tends to `1/(1 + t⟨u, w⟩B)` (`t = 1`; gap at `n = 4000` at most 3e-3), so the
    generation over `n` tends to `W u` (its transform at every `w ≥ 0`)."""
    Q = critical_law(shape)
    if not primitive(shape, Q):
        pytest.skip("a periodic mean matrix: (c)")
    r = phases.critical_reading(shape, Q)
    assert r.primitive
    rng = np.random.default_rng(53)
    for w in [*np.eye(len(shape.n)), rng.random(len(shape.n)), rng.random(len(shape.n))]:
        got = phases.yaglom_transform(shape, Q, 4000, 1.0, w)
        assert np.max(np.abs(got - 1 / (1 + float(r.u @ w) * r.B))) <= 3e-3


def test_I53_c_periodicity():
    """I.53(c), W-I.53(c), and the battery's periodic `mutual` at a critical law: from `A` the nodes at an even depth are
    all `A` and at an odd depth all `B` (the transform of the other axis is exactly one), so `gen_n/n` has no limit
    direction, while (a)'s transform still tends to `1/(1 + tB)`."""
    from witnesses import W_I_53_c as W

    from grammars import mutual

    for g, Q in ((W.grammar(), W.LAW), (mutual(), critical_law(mutual()))):
        r = phases.critical_reading(g, Q)
        assert not r.primitive and r.period == 2
        A, B = np.eye(2)
        for n in (400, 401):
            off_axis = B if n % 2 == 0 else A
            assert phases.yaglom_transform(g, Q, n, 1.0, off_axis)[0] == pytest.approx(1.0, abs=1e-12)
        assert abs(phases.yaglom_transform(g, Q, 4000, 1.0, r.v)[0] - 1 / (1 + r.B)) <= 3e-3


def test_I53_d_the_analytic_core(shape):
    """I.53(d): if `n(𝟙 − s_n) = c v` then `n(𝟙 − T^n(s_n)) → (c/(1 + cB)) v` (`c = 0.5, 3`), and at a primitive system, for
    every `z ≥ 0`, `n(𝟙 − s_n) = z` gives `→ (⟨u, z⟩/(1 + ⟨u, z⟩B)) v`; the gap at `n = 4000` at most 5e-3 relative."""
    from scfg import finishing

    Q = critical_law(shape)
    r = phases.critical_reading(shape, Q)
    n = 4000
    zs = [0.5 * r.v, 3.0 * r.v]
    if r.primitive:
        zs += [np.random.default_rng(4).random(len(shape.n)) * 2]
    for z in zs:
        got = n * finishing.complement_iterate(shape, Q, z / n, n)
        c = float(r.u @ z)
        assert np.allclose(got, c / (1 + c * r.B) * r.v, rtol=5e-3)


# ---------------------------------------------------------------------------------------------- I.55


def supercritical_shapes(shape):
    Q = supercritical_law(shape, 0, 1.3)
    return Q, phases.supercritical_reading(shape, Q)


def growth_sample(g, Q, R, n, v, rho, runs, rng):
    Z = np.array([simulate(g, Q, R, n, rng)[n] for _ in range(runs)])
    return Z, Z @ v / rho**n


def test_I55_a_a_fair_game(shape):
    """I.55(a): `W_n = ⟨Z_n, v⟩/ρ^n` has mean `v_R` and variance `Σ_{k<n} ρ^{−2(k+1)} (M^k σ²)_R` (3000 runs, `ρ^n ≈ 20`:
    the mean within 5 SE, the variance within 5 SE of a variance), which increases to the package's `Var W`
    (`((ρ²I − M)^{-1} σ²)_R`, against the series summed until its terms fall below rounding); `E W = v_R`."""
    Q, r = supercritical_shapes(shape)
    M = O.mean_matrix(shape, Q)
    rho, u, v = perron(M)
    assert r.spectral_radius == pytest.approx(rho) and np.allclose(r.v, v)
    cv = shape.C @ v
    sigma2 = np.bincount(shape.prod_rule, Q * cv**2) - np.bincount(shape.prod_rule, Q * cv) ** 2
    assert np.allclose(r.offspring_variance, sigma2)
    series, scaled = np.zeros(len(shape.n)), np.eye(len(shape.n))
    for k in range(int(600 / math.log(rho))):  # rho^{-2(k+1)} M^k = (M/rho)^k / rho^{k+2}; the rest below rounding
        series += scaled @ sigma2 / rho ** (k + 2)
        scaled = scaled @ M / rho
    assert np.all(np.isfinite(r.limit_variance)) and np.allclose(r.limit_mean, v)
    assert np.allclose(r.limit_variance, series, rtol=1e-10)
    n = max(2, math.ceil(math.log(20) / math.log(rho)))
    finite = sum(np.linalg.matrix_power(M, k) @ sigma2 / rho ** (2 * (k + 1)) for k in range(n))
    assert np.all(finite <= r.limit_variance * (1 + 1e-12))
    rng = np.random.default_rng(55)
    R = 0
    _, W = growth_sample(shape, Q, R, n, v, rho, 3000, rng)
    assert abs(W.mean() - v[R]) <= 5 * W.std(ddof=1) / math.sqrt(len(W))
    m4 = np.mean((W - W.mean()) ** 4)
    assert abs(W.var(ddof=1) - finite[R]) <= 5 * math.sqrt(max(m4 - W.var() ** 2, 1e-12) / len(W))


def test_I55_a_the_kind_witness():
    """I.55's Kind witness: `S → ⟨S⟩⟨S⟩ | ε` at `(0.6, 0.4)`: `ρ = 1.2`, `q = 2/3`, `E W = 1`, `Var W = 4`."""
    g = scfg.Grammar.from_text("S -> S S | ε")
    r = phases.supercritical_reading(g, np.array([0.6, 0.4]))
    assert r.spectral_radius == pytest.approx(1.2) and r.finishing[0] == pytest.approx(2 / 3)
    assert r.limit_mean[0] == pytest.approx(1.0) and r.limit_variance[0] == pytest.approx(4.0)
    assert r.offspring_variance[0] == pytest.approx(0.96)


def test_I55_b_growth_exactly_on_survival(shape):
    """I.55(b): the fixed points of `T_Q` in `[0, 1]^V` are exactly `q` and `𝟙` (every root `scipy.optimize.root` finds
    from 40 random starts that lies in the cube); `Q_R(W = 0) = q_R`: the fraction of 3000 runs extinct at generation `n`
    within 5 SE of `T_Q^n(0)_R`, which is within 1e-3 of `q_R`; on survival `W > 0`: the runs alive at `n` with
    `W_n < v_R/100` are at most 2% of all runs."""
    Q, r = supercritical_shapes(shape)
    rng = np.random.default_rng(550)
    for _ in range(40):
        sol = root(lambda y: tree_step(shape, Q, y) - y, rng.random(len(shape.n)), tol=1e-14)
        y = sol.x
        if sol.success and np.all((y >= -1e-9) & (y <= 1 + 1e-9)) and np.max(np.abs(tree_step(shape, Q, y) - y)) < 1e-10:
            assert np.allclose(y, r.finishing, atol=1e-6) or np.allclose(y, 1.0, atol=1e-6)
    rho, _, v = perron(O.mean_matrix(shape, Q))
    n = max(4, math.ceil(math.log(60) / math.log(rho)))
    while 1 - phases.depth_tail(shape, Q, n)[n, 0] < r.finishing[0] - 1e-3:
        n += 2
    Z, W = growth_sample(shape, Q, 0, n, v, rho, 3000, rng)
    extinct = np.mean(Z.sum(axis=1) == 0)
    want = 1 - phases.depth_tail(shape, Q, n)[n, 0]
    assert abs(extinct - want) <= 5 * math.sqrt(want * (1 - want) / len(Z))
    assert np.mean((Z.sum(axis=1) > 0) & (v[0] / 100 > W)) <= 0.02


def test_I55_b_the_reducible_witness():
    """W-I.55: at `β = 3/5`, `ρ = 6/5` with the strictly positive `v = (5/6, 1, 1)`, and `(5/6, 1, 2/3)` is a fixed point of
    `T_Q` that is neither `q` nor `𝟙` (the supercritical reading is refused: reducible); (a) holds there (`E W_n = v_s`,
    3000 runs). At `β = 4/5`, `v = (5/16, 0, 1)` at `ρ = 8/5`, `q_s = 11/24`, and `Q_s(W = 0) ≥ 1/2 > q_s` (the runs with
    `W_n = 0` at `n = 8`, within 5 SE)."""
    from witnesses import W_I_55 as W

    g = W.grammar()
    Q = W.law(0.6)
    M = O.mean_matrix(g, Q)
    assert O.rho(M) == pytest.approx(1.2) and np.allclose(M @ W.V_AT_THREE_FIFTHS, 1.2 * W.V_AT_THREE_FIFTHS)
    x = W.THIRD_FIXED_POINT
    q = phases.phase(g, Q).finishing
    assert np.allclose(tree_step(g, Q, x), x) and not np.allclose(x, q) and not np.allclose(x, 1.0)
    with pytest.raises(Refused):
        phases.supercritical_reading(g, Q)
    rng = np.random.default_rng(5500)
    _, Wn = growth_sample(g, Q, 0, 10, W.V_AT_THREE_FIFTHS, 1.2, 3000, rng)
    assert abs(Wn.mean() - W.V_AT_THREE_FIFTHS[0]) <= 5 * Wn.std(ddof=1) / math.sqrt(len(Wn))
    Q = W.law(0.8)
    M = O.mean_matrix(g, Q)
    assert O.rho(M) == pytest.approx(1.6) and np.allclose(M @ W.V_AT_FOUR_FIFTHS, 1.6 * W.V_AT_FOUR_FIFTHS)
    qs = phases.phase(g, Q).finishing[0]
    assert qs == pytest.approx(11 / 24, abs=1e-12)
    _, Wn = growth_sample(g, Q, 0, 8, W.V_AT_FOUR_FIFTHS, 1.6, 3000, rng)
    zero = np.mean(Wn == 0)
    assert zero >= 0.5 - 5 * math.sqrt(0.25 / len(Wn)) and zero > qs + 0.02


def test_I55_c_the_direction(shape):
    """I.55(c): at a primitive `M_Q`, `Z_n/ρ^n − W_n u → 0` in mean square: the mean of `‖Z_n/ρ^n − W_n u‖²` over 2000
    runs at `n₂ = n₁ + 6` below half its value at `n₁` (geometric decay); at a periodic `M_Q` (the battery's `mutual`)
    it does not decay."""
    Q, r = supercritical_shapes(shape)
    rho, u, v = perron(O.mean_matrix(shape, Q))
    assert np.allclose(r.u, u, rtol=1e-9) and np.allclose(r.v, v, rtol=1e-9)  # the reading's direction: the left Perron vector
    if len(shape.n) == 1:
        pytest.skip("one rule: Z_n/ρ^n = W_n u exactly")
    rng = np.random.default_rng(56)
    n1 = max(3, math.ceil(math.log(10) / math.log(rho)))
    dist = []
    for n in (n1, n1 + 6):
        Z, W = growth_sample(shape, Q, 0, n, v, rho, 2000, rng)
        dist.append(np.mean(np.sum((Z / rho**n - W[:, None] * u) ** 2, axis=1)))
    if r.primitive:
        assert dist[1] <= dist[0] / 2
    else:
        assert dist[1] > dist[0] / 2
