"""The size tables: the size strata in blocks of equal mass (`counting.BlockTables`) and the heavy mass
`P^≥_n(θ)` of V.D19 (`SizeTables.heavy_mass`; V.24(h) reads it, V.36's heavy witness bounds it at the tie)."""

import itertools
import math

import numpy as np
import pytest
from witnesses import W_V_36

import scfg
from grammars import BATTERY
from scfg.counting import BlockTables, SizeTables, counting_sequence
from scfg.errors import InvalidArgument, OutOfRange, Refused


def skewed(g, seed):
    """`g` priced at the unit charge and a random share vector: a law with many masses per size."""
    rng = np.random.default_rng(seed)
    w = np.exp(rng.normal(size=len(g.productions)))
    tot = np.bincount(g.prod_rule, w)
    return g.price(shares=w * g.n[g.prod_rule] / tot[g.prod_rule])


def brute_masses(priced, rule, n):
    """`ln P(τ)` of every derivation of `rule` of size `n`, by my own expansion (the oracle)."""
    g = priced.grammar
    logP = np.asarray(priced.probabilities.log)
    by_rule = {name: [p for p in g.productions if p.rule == name] for name in g.rules}
    pos = g.production_positions

    def expand(R, k):
        out = []
        for p in by_rule[R]:
            kids = list(p.refs)
            lp = float(logP[pos[p.key]])
            if not kids:
                if k == 1:
                    out.append(lp)
                continue
            for split in itertools.product(range(1, k), repeat=len(kids)):
                if sum(split) != k - 1:
                    continue
                parts = [expand(c, s) for c, s in zip(kids, split)]
                for combo in itertools.product(*parts):
                    out.append(lp + sum(combo))
        return out

    return expand(rule, n)


# -- the block tables ------------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_blocks_add_up_to_the_counting_sequence_and_the_size_law(make):
    """Every size: the block counts sum to the counting sequence `|Der_n|` and `Σ_b d_b π_b` is the size law `p_n` (II.24 in
    the monomial semiring), at a skewed law."""
    g = make()
    p = skewed(g, 3)
    H = 9
    bt = BlockTables(g, log_P=np.asarray(p.probabilities.log), horizon=H, max_blocks=10_000)
    tab = SizeTables.of(p, horizon=H)
    cen = counting_sequence(g, H)
    for n in range(1, H + 1):
        t = bt.table(g.start, n)
        assert sum(t.values()) == cen[n]
        lc, lm = bt.blocks(g.start, n)
        if len(lc):
            assert np.logaddexp.reduce(lc + lm) == pytest.approx(tab.log_mass(g.start)[n], rel=1e-12, abs=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_blocks_are_the_derivations_by_mass(make):
    """Against my own enumeration: the multiset of derivation masses of each size is the blocks' (each block `d_b`
    derivations of mass `π_b`)."""
    g = make()
    p = skewed(g, 5)
    bt = BlockTables(g, log_P=np.asarray(p.probabilities.log), horizon=6, max_blocks=10_000)
    for n in range(1, 7):
        mine = sorted(brute_masses(p, g.start, n))
        lc, lm = bt.blocks(g.start, n)
        theirs = sorted(itertools.chain.from_iterable([m] * int(round(math.exp(c))) for c, m in zip(lc, lm)))
        assert len(mine) == len(theirs)
        assert np.allclose(mine, theirs, rtol=1e-12, atol=1e-12)


def test_the_tie_has_two_blocks_per_size():
    """W-V.36: `A`'s one derivation of mass `π_A a^{n−2}(1 − a)` and `3·2^{n−2}` through `B` of mass
    `(1 − π_A)(a/2)^{n−2}(1 − a)/3` each (V.36: the two size strata at `n ≥ 2`)."""
    p = W_V_36.priced()
    bt = BlockTables(p.grammar, log_P=np.asarray(p.probabilities.log), horizon=40)
    assert bt.most_blocks("S") == 2
    for n in range(2, 41):
        t = bt.table("S", n)
        assert sorted(t.values()) == [1, W_V_36.b_count(n)]
        lc, lm = bt.blocks("S", n)
        size_strata = sorted(np.exp(lc + lm))
        assert size_strata == pytest.approx(sorted([W_V_36.a_size_stratum(n), W_V_36.b_size_stratum(n)]), rel=1e-12)


def test_the_cap_refuses_a_base_with_many_masses_per_size():
    """`S → a S | b S | c` at skewed rows: `n` blocks at size `n` (the number of `b`s), refused past the cap."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    p = g.import_probabilities({"S": [0.6, 0.05, 0.35]})
    with pytest.raises(Refused):
        BlockTables(g, log_P=np.asarray(p.probabilities.log), horizon=40, max_blocks=16)
    bt = BlockTables(g, log_P=np.asarray(p.probabilities.log), horizon=12, max_blocks=16)
    assert bt.most_blocks("S") == 12
    with pytest.raises(OutOfRange):
        bt.table("S", 13)


# -- the heavy mass (V.D19) ------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_heavy_mass_against_the_blocks(make):
    """`P^≥_n(θ) = Σ_{τ: P(τ|n) ≥ θ} P(τ|n)` from the branch-and-bound walk equals the blocks' sum, at several
    thresholds and a skewed law (an independent route: the blocks enumerate every mass of the size)."""
    g = make()
    p = skewed(g, 9)
    H = 10
    tab = SizeTables.of(p, horizon=H)
    bt = BlockTables(g, log_P=np.asarray(p.probabilities.log), horizon=H, max_blocks=10_000)
    for n in range(1, H + 1):
        lc, lm = bt.blocks(g.start, n)
        for theta in (0.003, 0.02, 0.1, 0.25, 0.5, 0.9, 1.0):
            if not len(lc):
                assert tab.heavy_mass(n, theta) == 0.0
                continue
            share = np.exp(lm - np.logaddexp.reduce(lc + lm))
            heavy = share >= theta * (1 - 1e-12)
            exact = float(np.sum(np.exp(lc[heavy]) * share[heavy]))
            assert tab.heavy_mass(n, theta) == pytest.approx(exact, abs=1e-12)


def test_heavy_mass_at_the_tie_witness():
    """V.36, witness: the heavy mass at the tie. At every `n ≥ 2` the size strata are `π_A a^{n−2}(1 − a)` (`A`) and
    `π_B a^{n−2}(1 − a)` (`B`); `A`'s derivation carries the share `π_A` of its size, so `P^≥_n(π_A) ≥ π_A` at every
    attainable size — equal to `π_A` once `B`'s derivations each carry less (`(1 − π_A)/(3·2^{n−2}) < π_A`), one at
    the sizes where they are heavy too. Several start rows and rows `a`; sizes to 400."""
    for pi_a, a in ((0.3, 0.5), (0.1, 0.8), (0.7, 0.3), (0.5, 0.5)):
        p = W_V_36.priced(pi_a, a)
        tab = SizeTables.of(p, horizon=60)
        for n in (2, 3, 4, 5, 8, 20, 60):
            assert tab.mass("S")[n] == pytest.approx(W_V_36.a_size_stratum(n, pi_a, a) + W_V_36.b_size_stratum(n, pi_a, a),
                                                     rel=1e-12)
            hm = tab.heavy_mass(n, pi_a)
            b_share = (1 - pi_a) / W_V_36.b_count(n)
            expected = 1.0 if b_share >= pi_a else pi_a
            assert hm == pytest.approx(expected, rel=1e-9) and hm >= pi_a * (1 - 1e-9)
        assert tab.heavy_mass(400, pi_a) == pytest.approx(pi_a, rel=1e-9)
        assert tab.heavy_mass(1, pi_a) == 0.0  # no derivation of size one: unattainable


def test_no_heavy_derivation_on_the_branching_flat_law():
    """V.24-W1's shape: at the flat law of `S → a S | b S | c` the `2^{n−1}` derivations of size `n` share it
    equally, so the heavy mass at `θ` is one while `2^{n−1} ≤ 1/θ` and zero after (no derivation is heavy)."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    p = g.import_probabilities({"S": [0.3, 0.3, 0.4]})
    tab = SizeTables.of(p, horizon=10)
    for n in range(1, 12):
        hm = tab.heavy_mass(n, 0.1)
        assert hm == (pytest.approx(1.0) if 2 ** (n - 1) <= 10 else 0.0)
    with pytest.raises(InvalidArgument):
        tab.heavy_mass(3, 0.0)
