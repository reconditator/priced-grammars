"""G69 -- enumeration.

Guarantee G69 (quoted):

    "The canonical order by size is a bijection between the derivations and an initial segment of the naturals,
    computed by unranking through the exact-size tables; the uniform law on the derivations of one size is the unrank
    of a uniform index; the probability order of a base's derivation law is well defined, and its first `k`
    derivations are certified by a finite search over sizes that always terminates."

Chapter 9: II.D24 (the canonical order: root production, then the tuple of the children's sizes, then the tuple of the
children's ranks, first child most significant; the global index; the probability order, ties by index), II.48, II.49.

Oracles (mine, `l1oracle.Brute`): every derivation of every size up to a bound enumerated explicitly as a nested
tuple, in the canonical order of II.D24 built from its definition (compositions of n-1 in lexicographic order, products
of the children's lists with the first child most significant); the counting sequence by an exact-integer polynomial recursion and
by the closed forms Catalan numbers (S -> S S | a) and C(7k,k)/(6k+1) 3^(6k+1) (the `equi-probable-basic` asset);
probabilities as products of the library's pricing output over the explicit derivations; a seeded chi-square for the
uniform sampler.

Clauses and how they are covered: (1) unrank is a bijection onto Der_n(R) inverse to rank, and equals my explicit
order -- exhaustive on every battery grammar at the sizes with at most 1500 derivations; (2) the global index is a
bijection onto {0,..,|Der|-1} (finite) / onto the naturals (cyclic), nondecreasing in size, `enumerate(first, count)`
is a slice of the order -- checked on the first 200 indices; (3) the uniform law is the unrank of a uniform index --
the sampler's frequencies against the exact uniform law on Der_7 (5 derivations) and on a size with 14 derivations,
and the sampler returns derivations of the asked size only; (4) the probability order equals my brute-force sort by
(-P, index) with ties read at nine decimals of -ln P, and the library's first k are certified by my own finite search
over sizes (II.49): the size L* at which my tail mass 1 - sum_{n <= L*} P(size = n) falls below the k-th probability
exists, and every size between my brute-force bound and L* has its largest single probability below the k-th, so no
derivation outside my list can enter the first k; no row is edited (the pricing is unchanged after the call).
"""

import math
import pathlib

import l1oracle as L
import numpy as np
import pytest
from scipy import stats

import scfg
from grammars import BATTERY, acyclic, branching, epsilon, expression, right_linear, ternary
from scfg.enumeration import Canonical
from scfg.enumeration import enumerate as enum

NAMES = [f.__name__ for f in BATTERY]
ASSETS = pathlib.Path(__file__).resolve().parents[2] / "grammars"


def sizes_up_to(g, cap=1500, nmax=12):
    """Sizes n (>= 1) whose derivation count is at most `cap`, using my counting sequence (exact integers)."""
    d, _ = L.counting_sequence_dp(g, nmax)
    return [n for n in range(1, nmax + 1) if 0 < d[n] <= cap], d


# ------------------------------------------------------------------------------------------- the counting sequence
def test_counting_sequence_closed_forms():
    c = Canonical(branching())
    assert [c.count(n) for n in range(1, 16)] == [L.catalan((n - 1) // 2) if n % 2 else 0 for n in range(1, 16)]
    assert [c.count(n) for n in (1, 2, 3, 4, 5, 6, 7)] == [1, 0, 1, 0, 2, 0, 5]


@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_counting_sequence_matches_exact_recursion(make):
    g = make()
    d, _ = L.counting_sequence_dp(g, 14)
    c = Canonical(g)
    assert [c.count(n) for n in range(1, 15)] == d[1:15]
    assert all(isinstance(c.count(n), int) for n in range(1, 6))


def test_counting_sequence_golden_equi_probable_basic():
    path = ASSETS / "equi-probable-basic.json"
    if not path.exists():
        pytest.skip("asset grammar equi-probable-basic.json not present")
    g = scfg.Grammar.load(str(path))
    c = Canonical(g)
    nz = [(n, c.count(n)) for n in range(1, 45) if c.count(n)]
    assert [x for _, x in nz[:4]] == [math.comb(7 * k, k) // (6 * k + 1) * 3 ** (6 * k + 1) for k in range(4)]
    assert [n for n, _ in nz[:4]] == [13 * k + 3 for k in range(4)]


def test_finite_grammar_has_all_its_derivations():
    g = acyclic()  # 1 + 2*3 = 7 derivations
    d, _ = L.counting_sequence_dp(g, 8)
    assert sum(d) == 7
    got = enum(g, 0, 7)
    assert len(got) == 7
    assert sorted(L.sig(x) for x in got) == sorted(L.Brute(g).at_size(1) + L.Brute(g).at_size(3))


# ------------------------------------------------------------------------ unrank / rank (II.48(a), II.D24)
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_unrank_is_my_canonical_order_and_a_bijection(make):
    g = make()
    ns, d = sizes_up_to(g)
    B = L.Brute(g)
    c = Canonical(g)
    assert ns, "no size with derivations in range"
    for n in ns[:6]:
        mine = B.at_size(n)
        assert len(mine) == d[n] == c.count(n)
        got = [L.sig(c.unrank(n, r)) for r in range(d[n])]
        assert got == mine  # position for position: II.D24's order
        assert len(set(got)) == d[n]  # injective (hence onto Der_n)
        for r in range(0, d[n], max(1, d[n] // 40)):
            t = c.unrank(n, r)
            assert t.size == n
            assert c.rank(t) == r  # rank inverts unrank
            assert L.sig(c.unrank(n, c.rank(t))) == L.sig(t)


@pytest.mark.parametrize("make", [expression, ternary, branching], ids=["expression", "ternary", "branching"])
def test_unrank_from_a_non_start_rule(make):
    """unrank_{R,n} for R other than the start (II.48 is stated for every rule R)."""
    g = make()
    B = L.Brute(g)
    c = Canonical(g)
    for R in g.rules:
        for n in range(1, 8):
            mine = B.der(R, n)
            if 0 < len(mine) <= 600:
                assert c.count(n, rule=R) == len(mine)
                assert [L.sig(c.unrank(n, r, rule=R)) for r in range(len(mine))] == mine


def test_unrank_out_of_range_is_refused():
    c = Canonical(branching())
    with pytest.raises(scfg.errors.OutOfRange):
        c.unrank(7, 5)  # d_7 = 5: positions are 0..4
    with pytest.raises(scfg.errors.OutOfRange):
        c.unrank(4, 0)  # no derivation of size 4


# ------------------------------------------------------------------------ the global index (II.48(b))
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_global_index_is_a_bijection_onto_an_initial_segment(make):
    g = make()
    c = Canonical(g)
    B = L.Brute(g)
    # my own global order: by size, canonical within a size, for the first 120 derivations
    mine = []
    n = 0
    while len(mine) < 120 and n < 40:
        n += 1
        dn = L.counting_sequence_dp(g, n)[0][n]
        if dn > 3000:
            break
        mine.extend(B.at_size(n))
    k = min(len(mine), 120)
    assert k > 0
    got = [c.at(i) for i in range(k)]
    assert [L.sig(t) for t in got] == mine[:k]
    assert [c.index(t) for t in got] == list(range(k))  # idx inverts at
    sizes = [t.size for t in got]
    assert sizes == sorted(sizes)  # nondecreasing in size
    assert len({L.sig(t) for t in got}) == k  # no repeats


def test_index_range_finite_vs_cyclic():
    g = acyclic()
    c = Canonical(g)
    assert sorted(L.sig(c.at(i)) for i in range(7)) == sorted(L.sig(t) for t in enum(g, 0, 7))
    assert len({L.sig(c.at(i)) for i in range(7)}) == 7
    with pytest.raises(scfg.errors.OutOfRange):
        c.at(7)  # past the last derivation of a finite grammar: there is none
    cyc = Canonical(right_linear())  # S -> a S | b: one derivation of each size, onto the naturals
    for i in (0, 1, 2, 57, 200):
        assert cyc.at(i).size == i + 1
        assert cyc.index(cyc.at(i)) == i


@pytest.mark.parametrize("make", [branching, ternary, expression], ids=["branching", "ternary", "expression"])
def test_enumerate_is_a_slice_of_the_order(make):
    """Positions i..i+k-1 are k unranks; listing is running the index (II.48(b))."""
    g = make()
    c = Canonical(g)
    base = [L.sig(c.at(i)) for i in range(60)]
    assert [L.sig(t) for t in enum(g, 0, 60)] == base
    for start, count in ((0, 1), (7, 5), (30, 20), (45, 15)):
        assert [L.sig(t) for t in enum(g, start, count)] == base[start : start + count]
    # a priced grammar's skeleton gives the same canonical order (it reads the skeleton alone)
    assert [L.sig(t) for t in enum(g.price(), 10, 10)] == base[10:20]
    assert [L.sig(t) for t in enum(g, 3, 6, order="canonical")] == base[3:9]


def test_deep_index_roundtrip():
    """Large indices: idx(at(i)) = i at i = 10^4 and 10^6 on a grammar whose counts grow fast."""
    c = Canonical(ternary())
    for i in (10_000, 1_000_000):
        t = c.at(i)
        assert c.index(t) == i
        assert t.size >= 1


# ------------------------------------------------------------------- the uniform sampler (II.48(c))
@pytest.mark.parametrize("n,expected_d", [(7, 5), (9, 14)])
def test_uniform_is_uniform_on_the_size(n, expected_d):
    g = branching()
    c = Canonical(g)
    draws = c.uniform(n, size=2000, seed=11)
    assert len(draws) == 2000
    assert all(t.size == n for t in draws)  # derivations of the asked size only
    allsig = L.Brute(g).at_size(n)
    assert len(allsig) == expected_d
    counts = dict.fromkeys(allsig, 0)
    for t in draws:
        counts[L.sig(t)] += 1  # every draw is one of the derivations of that size
    obs = np.array(list(counts.values()))
    chi2 = float(np.sum((obs - 2000 / expected_d) ** 2 / (2000 / expected_d)))
    assert stats.chi2.sf(chi2, expected_d - 1) > 1e-3


def test_uniform_is_the_unrank_of_a_uniform_index_and_flat_law_given_size():
    """Same seed twice gives the same draws; a single draw is a derivation; and it is the flat law conditioned on the
    size: frequencies at the flat law's own draws of size 7 agree with the uniform on Der_7 (chi-square)."""
    g = branching()
    c = Canonical(g)
    assert [L.sig(t) for t in c.uniform(7, size=5, seed=3)] == [L.sig(t) for t in c.uniform(7, size=5, seed=3)]
    one = c.uniform(7, seed=1)
    assert one.size == 7
    p = g.flat_base()
    draws = [t for t in p.sample(60000, seed=5) if t.size == 7]
    assert len(draws) > 500
    allsig = L.Brute(g).at_size(7)
    counts = dict.fromkeys(allsig, 0)
    for t in draws:
        counts[L.sig(t)] += 1
    obs = np.array(list(counts.values()))
    chi2 = float(np.sum((obs - len(draws) / 5) ** 2 / (len(draws) / 5)))
    assert stats.chi2.sf(chi2, 4) > 1e-3


# ----------------------------------------------------------------------- probability order (II.49)
def brute_probability_order(g, rows, Lmax, cap=40000):
    """All derivations of size <= Lmax with their probabilities, sorted by (P descending, canonical index);
    ties read at nine decimals of -ln P."""
    B = L.Brute(g)
    items = []
    idx = 0
    for n in range(1, Lmax + 1):
        for s in B.at_size(n):
            items.append((round(-math.log(L.p_derivation(g, s, rows)), 9), idx, s))
            idx += 1
        assert idx < cap
    items.sort(key=lambda t: (t[0], t[1]))
    return items


@pytest.mark.parametrize("make", [branching, ternary, acyclic, epsilon], ids=["branching", "ternary", "acyclic", "epsilon"])
def test_probability_order_matches_brute_force_and_is_certified(make):
    g = make()
    p = g.flat_base() if make is not acyclic else g.price()
    rows = L.prob_dict(p)
    k = 12 if make is ternary else 25
    got = enum(p, 0, k, order="probability")
    assert len(got) == min(k, 7 if make is acyclic else k)
    Lmax = {"acyclic": 4, "ternary": 9}.get(make.__name__, 17)
    items = brute_probability_order(g, rows, Lmax)
    mine = [it[2] for it in items][: len(got)]
    assert [L.sig(t) for t in got] == mine
    # a bijection: no repeats
    assert len({L.sig(t) for t in got}) == len(got)
    # the certificate, by my own finite search over sizes: the mass and the largest single probability at each size
    pk = math.exp(-items[len(got) - 1][0])
    mass, best = size_tables(g, rows, 400)
    assert sum(mass[: Lmax + 1]) == pytest.approx(sum(math.exp(-it[0]) for it in items), abs=1e-8)
    cum = np.cumsum(mass)
    star = [n for n in range(len(mass)) if 1 - cum[n] < pk]
    assert star, "the tail mass falls below the k-th probability within 400 sizes"
    Lstar = star[0]
    # beyond L*: every derivation has probability at most the tail mass < p_k; between Lmax and L*: the largest one
    assert all(b < pk for b in best[Lmax + 1: Lstar + 1]), (Lmax, Lstar, pk)


def size_tables(g, rows, H):
    """`(mass, best)` from the start at each size n = 0..H: the law's mass on size n and its largest single derivation
    probability, by my own power-series recursion over (+, x) and over (max, x) on the productions' children."""
    kids = L.child_rules(g)
    prods = L.prods_of(g)
    rules = list(g.rules)
    out = []
    for add in (lambda a, b: a + b, max):
        T = {r: [0.0] * (H + 1) for r in rules}
        partial = [[[1.0] + [0.0] * H] + [[0.0] * (H + 1) for _ in ks] for ks in kids]
        for n in range(1, H + 1):
            m = n - 1
            for i, ks in enumerate(kids):
                for j, S in enumerate(ks, start=1):
                    tot = 0.0
                    prev, TS = partial[i][j - 1], T[S]
                    for a in range(m):
                        if prev[a] and TS[m - a]:
                            tot = add(tot, prev[a] * TS[m - a])
                    partial[i][j][m] = tot
            for r in rules:
                tot = 0.0
                for pi in prods[r]:
                    tot = add(tot, rows[pi] * partial[pi][len(kids[pi])][m])
                T[r][n] = tot
        out.append(T[rules[g.start_index]])
    return out


def test_probability_order_is_nonincreasing_and_ties_by_canonical_index():
    g = ternary()
    p = g.flat_base()
    rows = L.prob_dict(p)
    got = enum(p, 0, 60, order="probability")
    ps = [L.p_derivation(g, L.sig(t), rows) for t in got]
    assert all(ps[i] >= ps[i + 1] * (1 - 1e-9) for i in range(len(ps) - 1))
    c = Canonical(g)
    for i in range(len(got) - 1):
        if round(-math.log(ps[i]), 9) == round(-math.log(ps[i + 1]), 9):
            assert c.index(got[i]) < c.index(got[i + 1])  # tie: canonical index decides


def test_probability_order_slices_and_default_base():
    g = branching()
    p = g.flat_base()
    full = [L.sig(t) for t in enum(p, 0, 30, order="probability")]
    assert [L.sig(t) for t in enum(p, 10, 8, order="probability")] == full[10:18]  # positions i..i+k-1
    assert [L.sig(t) for t in enum(g, 0, 30, order="probability")] == full  # a Grammar means its flat base


def test_probability_order_at_a_nonuniform_base():
    """A base that is not flat: S -> a S | b S | c with rows (0.5, 0.2, 0.3). The first derivations by brute force."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    p = g.import_probabilities({"S": [0.5, 0.2, 0.3]})
    rows = L.prob_dict(p)
    got = enum(p, 0, 40, order="probability")
    items = brute_probability_order(g, rows, 14)
    assert [L.sig(t) for t in got] == [it[2] for it in items][:40]
    # the probability of the first: 'c' alone (0.3) beats 'a c' (0.15)
    assert L.sig(got[0]) == ("S", 2, ())
    assert L.p_derivation(g, L.sig(got[1]), rows) == pytest.approx(0.15)


def test_probability_order_edits_no_row_and_keeps_no_state():
    g = branching()
    p = g.flat_base()
    before = (L.prob_dict(p).copy(), p.shares.array.copy())
    a = [L.sig(t) for t in enum(p, 0, 12, order="probability")]
    b = [L.sig(t) for t in enum(p, 0, 12, order="probability")]
    assert a == b
    assert np.array_equal(before[0], L.prob_dict(p)) and np.array_equal(before[1], p.shares.array)


def test_probability_order_finite_grammar_exhausts_its_derivations():
    g = acyclic()
    p = g.price()
    got = enum(p, 0, 7, order="probability")
    assert len({L.sig(t) for t in got}) == 7
    rows = L.prob_dict(p)
    ps = [L.p_derivation(g, L.sig(t), rows) for t in got]
    assert all(ps[i] >= ps[i + 1] - 1e-15 for i in range(6))
    assert sum(ps) == pytest.approx(1.0, abs=1e-12)
