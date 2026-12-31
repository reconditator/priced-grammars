"""G109 on countable skeletons -- the solved charge from below and from above on a ball, the rule truncation, the rate.

Guarantee G109 (quoted):

    "the iterate from zero at depth n reading at a rule only the productions of the rules within n references of it;
    the brackets close on Γ̄_sp, not on the output's expected charge, at a rate that need not be geometric (IX.12;
    IX.W1)"
    "Wherever III.6's modulus is positive … the iterates from zero and from a multiple of Γ̄_sp close on it
    geometrically, at the rate 1 − υ_min (IX.12(c′))"

Clauses: IX.12(a) (locality, the rule truncation), IX.12(c) (the gap on IX.W1), IX.12(c′) with IX.18(e) (the rate),
IX.121(a) (graded and Park soundness). Lean: `PricedGrammars.Book.ChapterIX.chargedPhiAtShares_iterate_congr_refBall`,
`PricedGrammars.Book.ChapterIX.antitone_tendsto_lfp_layerPhiAtShares_top`,
`PricedGrammars.Book.ChapterIX.witness_passStop_gap_bounds`, `PricedGrammars.Book.ChapterIX.iterate_envelopes`.
Public entry: `scfg.countable.solved_charge_ends`, `scfg.countable.rule_truncation_upper`.
"""

from __future__ import annotations

import itertools
from fractions import Fraction as F

import numpy as np
import pytest

from scfg import countable as cn


def w1_row(n):
    # IX.W1 (IX.12(b), the witness on IX.W1): R_n → a | ⟨R_{n+1}⟩, unit charge,
    # sp(a at R_n) = 1/(2(2 + 2^n)); Γ̄(R_k) = 2 + 2^k, the output's expected charge 2
    a = F(1, 2 * (2 + 2**n))
    return [(0, 1, a), (1, 1, 1 - a)]


W1 = cn.CountableGrammar.chain(w1_row, charge_floor=1, share_scale="one")


def test_locality_one_ball_gives_every_depth():
    # the iterate at depth j read on the ball of radius j equals the one read on a larger ball
    big = cn.solved_charge_ends(W1, 0, 40)
    for j in (3, 10, 25):
        small = cn.solved_charge_ends(W1, 0, j)
        assert small.lower == big.lower_iterates[j] and small.upper == big.upper_iterates[j]


def test_w1_closes_on_the_solved_charge_at_order_one_over_n_with_no_rate():
    # IX.12(c), witness: the rate on IX.W1: 3/(3n + 1) ≤ Γ̄(R_0) − Φ^n(0)(R_0) ≤ 6/(n + 2)
    e = cn.solved_charge_ends(W1, 0, 400)
    assert e.is_bracket and e.rate is None and e.gap_bound is None  # no geometric rate: order 1/n
    for n in (1, 10, 100, 400):
        assert 3 / (3 * n + 1) <= 3 - e.lower_iterates[n] <= 6 / (n + 2) + 1e-12
    gaps = 3 - e.lower_iterates[1:]
    assert gaps[-1] * 400 > 0.9  # n·gap stays bounded below: not geometric
    assert e.lower <= 3 <= e.upper < 3 + 1e-10  # closes on Γ̄ = 3, not on the expected charge 2


def test_w1_rule_truncation_in_logs():
    # rule truncations of IX.W1; Γ̄(R_n) = 2 + 2^n passes the largest double near n ≈ 1024 (log domain)
    uppers = [cn.rule_truncation_upper(W1, 0, d).upper for d in (2, 8, 64, 1100)]
    assert all(u >= 3 for u in uppers)
    assert all(b <= a + 1e-10 for a, b in itertools.pairwise(uppers))  # decreasing, up to the solver's tolerance
    assert uppers[-1] - 3 < 1e-8


def test_rate_where_every_rule_has_a_terminal_production():
    # a one-counter pattern with an interior terminal production: c = 1, B = 4, rate 1 − c/B
    half, quarter = F(1, 2), F(1, 4)
    g = cn.CountableGrammar.one_counter({(0, 0): [((), 1, half), (((1, 0),), 1, half)]},
                                        {0: [((), 1, quarter), (((1, 0), (1, 0)), 1, quarter),
                                             (((-1, 0),), 1, half)]}, 1)
    e = cn.solved_charge_ends(g, (0, 0), 60)
    assert e.is_bracket and e.rate == pytest.approx(0.75) and e.rate >= 0.75
    assert np.all(e.upper - e.lower_iterates <= e.gap_bound)
