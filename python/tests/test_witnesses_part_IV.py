"""Chapter 6's witness grammars and the clauses no other test reproduces.

Each test names the clause it mirrors and reproduces the statement's (or the book text's) numbers on the fixture of
`tests/witnesses/W_IV_*`. Already reproduced elsewhere, and not repeated here: IV.19(a)'s safety, locality and
exit-ratio clauses (`guarantees/test_g54_diversity.py::test_frozen_charge_at_every_share_vector`,
`::test_frozen_charge_exit_ratio_is_the_varieties_times_the_share_ratio`), IV.19(b)
(`::test_recharge_of_the_frozen_charge_is_a_safe_positive_charge_on_the_cut`) and IV.19(e)'s numbers
(`::test_witness_pricing_G_with_the_charge_priced_in_is_not_the_cut_pricing`, `test_diversity.py::test_cut_not_priced_in_witness`).
Every pricing here enters by a charge and a share vector (`price`, `with_shares`, `export_vector_pricing`) or is
offered to IMPORT; nothing edits a row. IV.16(b)'s unnormalised shares are not a share vector, so that pricing is
read from the fixed-point system itself (`solve.global_system`, `solve.solve_system`) and its output formula.
"""

import math

import numpy as np
import pytest
from witnesses import (
    W_IV_8_a,
    W_IV_8_b,
    W_IV_15_c,
    W_IV_15_d,
    W_IV_16_a,
    W_IV_16_b,
    W_IV_16_c,
    W_IV_19_d,
    W_IV_22_c_equal_sizes,
    W_IV_22_c_equal_totals,
)

from grammars import BATTERY
from scfg import Grammar, UnitCharge, chart, operator, solve
from scfg.errors import Refused
from scfg.families import DiversityCharge, export_vector_charge, export_vector_pricing, exports
from scfg.priced import price

D = DiversityCharge()
RTOL = 1e-10


# ------------------------------------------------------------------------------------------------------ helpers
def prod(g: Grammar, rule: str, i: int) -> int:
    """The array index of production `(rule, i)`."""
    return next(k for k, p in enumerate(g.productions) if (p.rule, p.index) == (rule, i))


def rule(g: Grammar, name: str) -> int:
    return g.rules.index(name)


def dense(g: Grammar, cut: bool) -> np.ndarray:
    return np.asarray(g.references(cut).todense(), dtype=float)


def radius(M: np.ndarray) -> float:
    return float(np.max(np.abs(np.linalg.eigvals(M)))) if M.size else 0.0


def component_of(g: Grammar) -> np.ndarray:
    cid = np.zeros(len(g.rules), dtype=int)
    for i, c in enumerate(g.condensation):
        cid[list(c.rules)] = i
    return cid


def random_shares(g: Grammar, rng: np.random.Generator, spread: float = 1.0) -> np.ndarray:
    """A share vector: positive, summing to `n_R` on every rule."""
    w = np.exp(spread * rng.normal(size=len(g.productions)))
    tot = np.bincount(g.prod_rule, w, minlength=len(g.rules))
    return w * g.n[g.prod_rule] / tot[g.prod_rule]


def system_pricing(g: Grammar, gamma: np.ndarray, m: np.ndarray, cut: bool):
    """The fixed point `Γ̄ = Φ(Γ̄)` of the (cut or full) system at `(γ, m)` and its output
    `P(p|R) = m_p Γ̄(R)/(n_R Γ̄(p))` with the mean matrix of the same skeleton — for unnormalised `m` (I.12(b))."""
    sys = solve.global_system(g, np.asarray(gamma, dtype=float), np.asarray(m, dtype=float), cut=cut)
    x, _, _ = solve.solve_system(sys)
    P = sys.m * x[sys.rule_of] / (sys.n[sys.rule_of] * operator.through(sys, x))
    C = dense(g, cut)
    M = np.zeros((len(g.rules), len(g.rules)))
    np.add.at(M, g.prod_rule, P[:, None] * C)
    return x, P, M


def derivation_sizes(g: Grammar):
    """Per production of an acyclic skeleton, the multiset of node counts of its derivations: `{size: count}`."""
    C = dense(g, False).astype(int)
    memo: dict[int, dict[int, int]] = {}

    def of_rule(r):
        if r not in memo:
            out: dict[int, int] = {}
            for k in np.flatnonzero(g.prod_rule == r):
                for s, c in of_prod(k).items():
                    out[s] = out.get(s, 0) + c
            memo[r] = out
        return memo[r]

    def of_prod(k):
        acc = {1: 1}
        for S in np.flatnonzero(C[k]):
            for _ in range(C[k, S]):
                nxt: dict[int, int] = {}
                for a, ca in acc.items():
                    for b, cb in of_rule(S).items():
                        nxt[a + b] = nxt.get(a + b, 0) + ca * cb
                acc = nxt
        return acc

    return [of_prod(k) for k in range(len(g.productions))], of_rule


def total_size(sizes: dict[int, int]) -> int:
    return sum(s * c for s, c in sizes.items())


# ------------------------------------------------------------------------------------------------------- IV.8
@pytest.mark.parametrize("k,j", [(2, 4), (3, 2), (2, 1), (4, 3)])
def test_E_IV_8_a_ratio_priced_stay_row_is_never_a_pricing_output(k, j):
    """IV.8(a): on `R → e | ⟨T⟩⟨R⟩^k` (`k ≥ 2`, `below(stay) = B = j ≥ 1`) a proper row with stay/exit ratio `B` has
    `M(R,R) = kB/(B+1) ≥ 1` (IMPORT refuses it: not subcritical); every pricing output at every positive charge and
    share vector is subcritical, so its stay/exit ratio is below `1/(k−1) ≤ 1 ≤ B`."""
    g = W_IV_8_a.grammar(k, j)
    e, s, R = prod(g, "R", 0), prod(g, "R", 1), rule(g, "R")
    B = float(j)
    b = g.price(charge=D)
    assert 1.0 / b.charge.array[s] == pytest.approx(B, rel=RTOL)  # below(stay) = eff_D(T) = j
    assert 1.0 / b.charge.array[e] == 1.0
    row = [1 / (B + 1), B / (B + 1)]
    assert k * row[1] == pytest.approx(k * B / (B + 1)) and k * B / (B + 1) >= 1
    if k == 2 and j == 4:
        assert k * row[1] == pytest.approx(8 / 5)
    with pytest.raises(Refused):
        g.import_probabilities({"R": row, "T": [1 / j] * j})
    rng = np.random.default_rng(80 + 10 * k + j)
    outputs = [b, b.with_shares(random_shares(g, rng, 2.0))]
    for _ in range(30):
        gamma = np.exp(rng.uniform(-6, 6, len(g.productions)))
        m = random_shares(g, rng, 2.0)
        outputs += [g.price(charge=gamma, shares=m), price(g, gamma, m, cut=True)]
    for p in outputs:
        P = p.probabilities.array
        assert p.mean_matrix()[R, R] == pytest.approx(k * P[s], rel=1e-12)
        assert k * P[s] < 1
        assert P[s] / P[e] < 1 / (k - 1) and P[s] / P[e] != B


@pytest.mark.parametrize("seed", range(4))
def test_E_IV_8_b_ceiling_between_two_stays(seed):
    """IV.8(b): two stays with equal in-component sum `I = Γ̄(R)` and `below` values `B₁, B₂` stand in the ratio
    `(m₁/m₂)·B₁(1 + B₂I)/(B₂(1 + B₁I)) < (m₁/m₂)(1 + B₂I)/(B₂I)`, a bound free of `B₁`; equal `below` (the stays through
    `X` and `Z`, `B = 2`) gives the share ratio. At the frozen charge (`B = 2, 3, 2`) and at arbitrary export vectors."""
    g = W_IV_8_b.grammar()
    R = rule(g, "R")
    stays = [prod(g, "R", i) for i in (1, 2, 3)]  # through X, Y, Z
    rng = np.random.default_rng(seed)
    m = random_shares(g, rng, 1.5) if seed else np.ones(len(g.productions))
    b = g.price(charge=D)
    pricings = [b.with_shares(m)]
    pool = {"R": 1.0, "X": float(rng.uniform(1, 9)), "Y": float(rng.uniform(1, 9)), "Z": float(rng.uniform(0.2, 9))}
    pricings.append(export_vector_pricing(g, pool, m))
    if seed == 0:
        assert [1 / b.charge.array[q] for q in stays] == pytest.approx([2.0, 3.0, 2.0], rel=RTOL)
    for q in pricings:
        P, I = q.probabilities.array, q.solved_charge.array[R]
        Bs = 1.0 / q.charge.array
        for p1 in stays:
            for p2 in stays:
                if p1 == p2:
                    continue
                B1, B2, ms = Bs[p1], Bs[p2], m[p1] / m[p2]
                ratio = P[p1] / P[p2]
                assert ratio == pytest.approx(ms * B1 * (1 + B2 * I) / (B2 * (1 + B1 * I)), rel=1e-9)
                assert ratio < ms * (1 + B2 * I) / (B2 * I)
    q = pricings[0]
    x, z = stays[0], stays[2]
    assert q.probabilities.array[x] / q.probabilities.array[z] == pytest.approx(m[x] / m[z], rel=1e-9)


# ------------------------------------------------------------------------------------------------------ IV.15
@pytest.mark.parametrize("seed", range(4))
def test_E_IV_15_a_monotone_in_the_exports_below(seed):
    """IV.15(a): `pool ≤ pool′` strictly below `C = {R}` gives `γ_{pool′} ≤ γ_pool` and `Γ̄_{pool′,m} ≤ Γ̄_{pool,m}` on
    `C` (the pool at `R` itself is not read); of the stays through `X` and `Y` (equal `inSum`, `below` 2 < 3 at the
    base's exports) the one through `Y` has the smaller solved charge through it and, at equal shares, the larger
    probability."""
    g = W_IV_8_b.grammar()
    R = rule(g, "R")
    rng = np.random.default_rng(10 + seed)
    m = random_shares(g, rng, 1.0) if seed else np.ones(len(g.productions))
    pool = {"R": 1.0, "X": 2.0, "Y": 3.0, "Z": 2.0}
    pool2 = {"R": 0.3, "X": 2.0 + rng.uniform(0, 3), "Y": 3.0 + rng.uniform(0, 3), "Z": 2.0 + rng.uniform(0, 3)}
    q, q2 = export_vector_pricing(g, pool, m), export_vector_pricing(g, pool2, m)
    onR = g.prod_rule == R
    assert np.all(q2.charge.array[onR] <= q.charge.array[onR] * (1 + 1e-15))
    assert q2.solved_charge.array[R] <= q.solved_charge.array[R] * (1 + 1e-12)
    # within the rule, at the pool of the base (B = 2, 3) and equal shares
    p = export_vector_pricing(g, pool, np.ones(len(g.productions)))
    x, y = prod(g, "R", 1), prod(g, "R", 2)
    through = p.charge.array + dense(g, True) @ p.solved_charge.array
    assert through[y] < through[x]
    assert p.probabilities.array[y] > p.probabilities.array[x]


@pytest.mark.parametrize("make", BATTERY + [W_IV_8_b.grammar, W_IV_15_d.grammar])
def test_E_IV_15_b_one_scale_per_component_is_a_gauge(make):
    """IV.15(b): on the cut skeleton at any positive charge and share vector, multiplying the charge on one component
    by `λ > 0` multiplies `Γ̄` there by `λ`, leaves `Γ̄` elsewhere, the chart, the mean matrix and every diversity
    (export) unchanged."""
    g = make()
    rng = np.random.default_rng(len(g.productions))
    gamma = np.exp(rng.uniform(-2, 2, len(g.productions)))
    m = random_shares(g, rng, 1.0)
    q = price(g, gamma, m, cut=True)
    cid = component_of(g)
    lam = 3.7
    for c in range(len(g.condensation)):
        inC = cid == c
        gamma2 = np.where(inC[g.prod_rule], lam * gamma, gamma)
        q2 = price(g, gamma2, m, cut=True)
        W, W2 = q.solved_charge.array, q2.solved_charge.array
        assert W2[inC] == pytest.approx(lam * W[inC], rel=1e-9)
        assert W2[~inC] == pytest.approx(W[~inC], rel=1e-9)
        assert q2.probabilities.array == pytest.approx(q.probabilities.array, rel=1e-9, abs=1e-15)
        assert np.allclose(q2.mean_matrix(), q.mean_matrix(), rtol=1e-9, atol=1e-15)
        assert np.allclose(exports(q2).log, exports(q).log, rtol=1e-8, atol=1e-10)


@pytest.mark.parametrize("c", [3.0, 0.4])
def test_E_IV_15_c_exports_are_not_a_gauge_witness(c):
    """IV.15(c) and its witness: multiplying every export by `c` multiplies a production's charge by `c^{−ext(p)}`;
    on `R → ⟨S⟩ | t` (`ext = 1, 0`) that is no common factor on the row of `R`; on the outside-uniform `A` of
    W_IV_15_d (`ext ≡ 1`) it is the common factor `1/c`."""
    g = W_IV_15_c.grammar()
    pool = {"R": 1.3, "S": 2.0}
    ratio = export_vector_charge(g, {k: c * v for k, v in pool.items()}) / export_vector_charge(g, pool)
    assert ratio[prod(g, "R", 0)] == pytest.approx(c ** -1, rel=1e-14)
    assert ratio[prod(g, "R", 1)] == pytest.approx(1.0, rel=1e-14)
    assert not np.isclose(ratio[prod(g, "R", 0)], ratio[prod(g, "R", 1)])
    h = W_IV_15_d.grammar()
    pool = {"A": 1.0, "X": 3.5, "Y": 2.0}
    ratio = export_vector_charge(h, {k: c * v for k, v in pool.items()}) / export_vector_charge(h, pool)
    onA = h.prod_rule == rule(h, "A")
    assert ratio[onA] == pytest.approx(np.full(onA.sum(), 1 / c), rel=1e-14)


@pytest.mark.parametrize("seed", range(4))
def test_E_IV_15_d_outside_uniform_component_has_the_unit_charge_rows(seed):
    """IV.15(d): on the outside-uniform component `{A}` of W_IV_15_d the Diversity pricing at any export vector has the
    rows of the unit-charge pricing of `G` (below priced in) at the same shares, whatever lies below."""
    g = W_IV_15_d.grammar()
    rng = np.random.default_rng(20 + seed)
    m = random_shares(g, rng, 1.0) if seed else np.ones(len(g.productions))
    onA = g.prod_rule == rule(g, "A")
    unit = g.price(charge=UnitCharge(), shares=m).probabilities.array[onA]
    if seed == 0:
        assert g.price(charge=D).probabilities.array[onA] == pytest.approx(unit, rel=1e-9)
    pool = {"A": 1.0, "X": float(rng.uniform(1, 50)), "Y": float(rng.uniform(1, 50))}
    assert export_vector_pricing(g, pool, m).probabilities.array[onA] == pytest.approx(unit, rel=1e-9)


# ------------------------------------------------------------------------------------------------------ IV.16
@pytest.mark.parametrize("L", range(1, 8))
def test_E_IV_16_a_size_not_variety(L):
    """IV.16(a): `S1`, `S2` both have unit-charge solved charge `L`, `|Der(S1)| = 1`, `|Der(S2)| = 2^{L−1}`; the unit
    charge at equal shares splits `R → ⟨S1⟩ | ⟨S2⟩` evenly, the Diversity base in the ratio `1 : 2^{L−1}`."""
    g = W_IV_16_a.grammar(L)
    R, S1, S2 = rule(g, "R"), rule(g, "S1_1"), rule(g, "S2_1")
    p1, p2 = prod(g, "R", 0), prod(g, "R", 1)
    assert dense(g, True)[g.prod_rule == R].sum() == 0  # both are exits
    u = g.price(charge=UnitCharge())
    assert u.solved_charge.array[S1] == pytest.approx(L, rel=1e-12)
    assert u.solved_charge.array[S2] == pytest.approx(L, rel=1e-12)
    assert u.probabilities.array[p1] == pytest.approx(u.probabilities.array[p2], rel=1e-12)
    _, of_rule = derivation_sizes(g)
    assert sum(of_rule(S1).values()) == 1 and sum(of_rule(S2).values()) == 2 ** (L - 1)
    b = g.price(charge=D)
    assert b.probabilities.array[p2] / b.probabilities.array[p1] == pytest.approx(2.0 ** (L - 1), rel=1e-10)
    assert exports(b).log[S2] == pytest.approx((L - 1) * math.log(2), abs=1e-10)


def test_E_IV_16_b_unnormalised_shares_witness():
    """IV.16(b, witness): on `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t1..t4` at the unit charge with the unnormalised shares
    `m_p = below(p)` (below at the frozen export vector: `1, 4; 1, 1, 1, 1`, so `Σ below = 5 > n_A = 2`): on the cut
    skeleton `Γ̄(A) = (−1 + √17)/4` and `ρ = (9 − √17)/4 > 1`; on `G` itself `Γ̄(A) = 1` and `ρ = 1` exactly; the
    Diversity base has `ρ = (21 − √185)/16`."""
    g = W_IV_16_b.grammar()
    A = rule(g, "A")
    b = W_IV_16_b.base()
    below = 1.0 / export_vector_charge(g, np.exp(exports(b).log))
    assert below == pytest.approx([1, 4, 1, 1, 1, 1], rel=RTOL)
    ones = np.ones(len(g.productions))
    x, P, M = system_pricing(g, ones, below, cut=True)
    assert x[A] == pytest.approx((-1 + math.sqrt(17)) / 4, rel=1e-12)
    assert radius(M) == pytest.approx((9 - math.sqrt(17)) / 4, rel=1e-12) and radius(M) > 1
    assert np.bincount(g.prod_rule, P) == pytest.approx([1.0, 1.0], rel=1e-12)  # proper, yet supercritical
    x, P, M = system_pricing(g, ones, below, cut=False)
    assert x[A] == pytest.approx(1.0, rel=1e-12)
    assert radius(M) == pytest.approx(1.0, rel=1e-12)
    assert radius(b.mean_matrix()) == pytest.approx((21 - math.sqrt(185)) / 16, rel=1e-12)
    assert b.spectral_radius() == pytest.approx((21 - math.sqrt(185)) / 16, rel=1e-12)


@pytest.mark.parametrize("make,pool", [
    (W_IV_8_b.grammar, {"R": 1.0, "X": 0.5, "Y": 0.5, "Z": 0.5}),
    (W_IV_16_b.grammar, {"A": 1.0, "T": 0.25}),
    (W_IV_15_d.grammar, {"A": 1.0, "X": 0.3, "Y": 1.0}),
])
def test_E_IV_16_b_dominated_unnormalised_shares_are_safe(make, pool):
    """IV.16(b): at the unit charge, the unnormalised shares `m_p = below(p)` with `Σ_p below(p) ≤ n_R` at every rule
    give a proper, strictly positive, subcritical pricing (I.12(b))."""
    g = make()
    below = 1.0 / export_vector_charge(g, pool)
    assert np.all(np.bincount(g.prod_rule, below) <= g.n + 1e-12)
    x, P, M = system_pricing(g, np.ones(len(g.productions)), below, cut=False)
    assert np.bincount(g.prod_rule, P) == pytest.approx(np.ones(len(g.rules)), rel=1e-12)
    assert np.all(P > 0) and radius(M) < 1


def test_E_IV_16_c_normalised_shares_lose_exit_balancing():
    """IV.16(c): the normalised shares `m_p = n_R below(p)/Σ_q below(q)` are a share vector; at the unit charge two
    exits stand in the ratio `(below(p)/below(p′))·(Γ̄(p′)/Γ̄(p))`, the variety ratio iff the solved charges
    through the exits coincide. W_IV_16_c: below `2, 2`, charges through `2, 3`, ratio `3/2 ≠ 1`; W_IV_16_a (`L = 3`): charges
    through `4, 4`, ratio `1/4`, the variety ratio."""
    for g, want, balanced in ((W_IV_16_c.grammar(), 1.5, False), (W_IV_16_a.grammar(3), 0.25, True)):
        b = g.price(charge=D)
        below = 1.0 / b.charge.array
        m = g.n[g.prod_rule] * below / np.bincount(g.prod_rule, below)[g.prod_rule]
        assert np.bincount(g.prod_rule, m) == pytest.approx(g.n.astype(float), rel=1e-14)  # a share vector
        u = g.price(charge=UnitCharge(), shares=m)
        p, q = prod(g, "R", 0), prod(g, "R", 1)
        through = u.charge.array + dense(g, False) @ u.solved_charge.array
        ratio = u.probabilities.array[p] / u.probabilities.array[q]
        assert ratio == pytest.approx(below[p] / below[q] * through[q] / through[p], rel=1e-12)
        assert ratio == pytest.approx(want, rel=1e-12)
        assert np.isclose(ratio, below[p] / below[q]) == balanced == np.isclose(through[p], through[q])


# ------------------------------------------------------------------------------------------------------ IV.19
@pytest.mark.parametrize("stay,kind", [(0.5, "super"), (1.5, "sub"), (1.0, "both")])
def test_E_IV_19_a_base_expected_charge_is_a_certified_start_witness(stay, kind):
    """IV.19(a), the certified start: on W_IV_16_b at the frozen charge, one evaluation of the cut operator at
    `(γ_D, m)` shows `Γ̄_D` a supersolution when the stay's share falls (then `Γ̄_{γ_D,m} ≤ Γ̄_D`) and a subsolution when it
    rises (then `Γ̄_D ≤ Γ̄_{γ_D,m}`); at equal shares it is both (the fixed point)."""
    g = W_IV_16_b.grammar()
    b = W_IV_16_b.base()
    m = np.array([2 - stay, stay, 1, 1, 1, 1], dtype=float)
    W_D = b.solved_charge.array
    phi = operator.operator(solve.global_system(g, b.charge.array, m, cut=True), W_D)
    W_m = b.with_shares(m).solved_charge.array
    if kind == "super":
        assert np.all(phi <= W_D) and phi[0] < W_D[0] and np.all(W_m <= W_D) and W_m[0] < W_D[0]
    elif kind == "sub":
        assert np.all(phi >= W_D) and phi[0] > W_D[0] and np.all(W_m >= W_D) and W_m[0] > W_D[0]
    else:
        assert phi == pytest.approx(W_D, rel=1e-12) and W_m == pytest.approx(W_D, rel=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_E_IV_19_a_certified_start_on_the_battery(make):
    """IV.19(a): whenever one evaluation shows `Γ̄_D` a super- (sub-)solution at `(γ_D, m)`, it is an upper (lower)
    bound of `Γ̄_{γ_D,m}`; share vectors moved along one rule's row toward each end show both cases."""
    g = make()
    b = g.price(charge=D)
    W_D = b.solved_charge.array
    rng = np.random.default_rng(len(g.productions) + 5)
    seen = set()
    candidates = [random_shares(g, rng, 1.0) for _ in range(6)]
    for r in np.flatnonzero(g.n >= 2):  # one rule's row tilted, every other row at equal shares
        k = np.flatnonzero(g.prod_rule == r)
        for t in (-1.5, 1.5):
            w = np.ones(len(g.productions))
            w[k] = np.exp(t * np.linspace(-1, 1, len(k)))
            candidates.append(w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule])
    for m in candidates:
        phi = operator.operator(solve.global_system(g, b.charge.array, m, cut=True), W_D)
        W_m = b.with_shares(m).solved_charge.array
        if np.all(phi <= W_D * (1 + 1e-14)):
            assert np.all(W_m <= W_D * (1 + 1e-9))
            seen.add("super")
        if np.all(phi >= W_D * (1 - 1e-14)):
            assert np.all(W_m >= W_D * (1 - 1e-9))
            seen.add("sub")
    assert seen  # at least one certified start on every shape


def test_E_IV_19_d_the_diversity_charge_is_not_data_witness():
    """IV.19(d): on `R → c | ⟨S⟩`, `S → s1 | s2` the base charges `R → ⟨S⟩` with `1/2`; masking `S` to `s1` gives the
    masked skeleton a base charging it `1`."""
    g = W_IV_19_d.grammar()
    b = g.price(charge=D)
    assert b.charge.array[prod(g, "R", 1)] == pytest.approx(0.5, rel=1e-14)
    q = b.mask(W_IV_19_d.MASK).priced
    h = q.grammar
    assert [(p.rule, p.index) for p in h.productions if p.rule == "S"] == [("S", 0)]
    assert q.charge.array[prod(h, "R", 1)] == pytest.approx(1.0, rel=1e-14)


# ------------------------------------------------------------------------------------------------------ IV.22
ACYCLIC_IV_22 = [W_IV_22_c_equal_sizes.grammar, W_IV_22_c_equal_totals.grammar, lambda: W_IV_16_a.grammar(4),
                 W_IV_16_c.grammar, W_IV_19_d.grammar,
                 lambda: Grammar.from_text('R -> A B | A "r" | B\nA -> "a" | B "a" | B B\nB -> "b1" | "b2" | "b3"')]


@pytest.mark.parametrize("make", ACYCLIC_IV_22)
def test_E_IV_22_a_b_cross_shares_are_the_size_fractions(make):
    """IV.22(a): every rule acyclic below; the Diversity base read in the unit accounting has cross shares
    `n_{R'}·T(p)/T(R')` (`T` the total size through `p`); IV.22(b): the base equals the unit charge's equal-share
    pricing on the reach iff every production of every reachable rule carries the same total size."""
    g = make()
    assert all(c.kind == "acyclic" for c in g.condensation)
    b = g.price(charge=D)
    sizes, _ = derivation_sizes(g)
    T = np.array([total_size(s) for s in sizes], dtype=float)
    cross = chart.read_off(g, b.probabilities.array, np.ones(len(g.productions)))
    want = g.n[g.prod_rule] * T / np.bincount(g.prod_rule, T)[g.prod_rule]
    assert cross == pytest.approx(want, rel=1e-10)
    agree = np.allclose(b.probabilities.array, g.price(charge=UnitCharge()).probabilities.array, rtol=1e-10)
    same_totals = all(np.ptp(T[g.prod_rule == r]) == 0 for r in range(len(g.rules)))
    assert agree == same_totals


def test_E_IV_22_c_equal_sizes_witness():
    """IV.22(c, equal sizes): every derivation from `R` has size 2, the totals are 4 (through `⟨A⟩`) and 2 (through
    `⟨B⟩`); the base puts `2/3` on `⟨A⟩`, the unit charge's equal-share pricing `1/2`: they disagree."""
    g = W_IV_22_c_equal_sizes.grammar()
    sizes, of_rule = derivation_sizes(g)
    assert of_rule(rule(g, "R")) == {2: 3}
    assert total_size(sizes[prod(g, "R", 0)]) == 4 and total_size(sizes[prod(g, "R", 1)]) == 2
    a = prod(g, "R", 0)
    assert g.price(charge=D).probabilities.array[a] == pytest.approx(2 / 3, rel=1e-12)
    assert g.price(charge=UnitCharge()).probabilities.array[a] == pytest.approx(1 / 2, rel=1e-12)


def test_E_IV_22_c_equal_totals_witness():
    """IV.22(c, equal totals): derivations through `⟨A⟩` have size 4, through `⟨B⟩` size 2; the totals are 4 and 4;
    both accountings put `1/3` on `⟨A⟩` and agree on every rule of the reach."""
    g = W_IV_22_c_equal_totals.grammar()
    sizes, _ = derivation_sizes(g)
    a, bb = prod(g, "R", 0), prod(g, "R", 1)
    assert sizes[a] == {4: 1} and sizes[bb] == {2: 2}
    assert total_size(sizes[a]) == 4 and total_size(sizes[bb]) == 4
    base, unit = g.price(charge=D).probabilities.array, g.price(charge=UnitCharge()).probabilities.array
    assert base[a] == pytest.approx(1 / 3, rel=1e-12) and unit[a] == pytest.approx(1 / 3, rel=1e-12)
    assert base == pytest.approx(unit, rel=1e-12)


# ------------------------------------------------------------------------------------------------------ IV.24
@pytest.mark.parametrize("make", BATTERY + [W_IV_8_b.grammar, W_IV_15_d.grammar, W_IV_16_b.grammar,
                                            lambda: Grammar.from_text('A -> A | "a"'),
                                            lambda: Grammar.from_text('A -> B "x" | "a"\nB -> A | "b"')])
def test_E_IV_D1_all_exit_iff_acyclic_component(make):
    """E-IV-D1: a rule is all-exit (no production references its own component) iff its component is acyclic."""
    g = make()
    cut = dense(g, True)
    for c in g.condensation:
        for r in c.rules:
            all_exit = not cut[g.prod_rule == r].any()
            assert all_exit == (c.kind == "acyclic"), (g.rules[r], c.kind)
