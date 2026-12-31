"""G109 on rules with infinitely many productions -- the two ends of the rule cut, and the charge floor they need.

Guarantee G109 (quoted):

    "Keeping part of every rule's productions brackets it as well (IX.145): with each rule's dropped productions
    replaced by one terminal production carrying their shares at a charge below theirs, positive and nondecreasing
    along kept families that increase and exhaust every row, the lower end rises to `Γ̄_sp` under (RF) at shares of
    finite share scale, with no productive skeleton and no charge floor"
    "The charge floor is needed for the cut, the renormalised cut and its rows, and the productive rule truncation
    (IX.W3; IX.145(h))"

Clauses: IX.D52, IX.145(a), (b), (c), (e), (f), (h), IX.12(d). Lean:
`PricedGrammars.Book.ChapterIX.ruleCutLowerEnd_le_chargedLfp`, `PricedGrammars.Book.ChapterIX.antitone_chargedLfp_keptShares`,
`PricedGrammars.Book.ChapterIX.ruleCut_ruleTruncation_joint_bracket_of_hasChargeFloor`,
`PricedGrammars.Book.ChapterIX.witness_passChain_tendsto_chargedLfp_keptShares_frontKept`,
`PricedGrammars.Book.ChapterIX.witness_passChain_tendsto_chargedLfp_rescaled_frontKept`,
`PricedGrammars.Book.ChapterIX.witness_passChain_monotone_tendsto_ruleCutLowerEnd`,
`PricedGrammars.Book.ChapterIX.witness_passChain_chargePerNode_rescaled_frontKept_zero`,
`PricedGrammars.Book.ChapterIX.witness_passChain_pricingOutput_injective`. Public entry: `scfg.countable.rule_cut_ends`,
`scfg.countable.cut_rows`.
"""

from __future__ import annotations

import itertools
from fractions import Fraction as F

import pytest

from scfg import countable as cn


def w3(c):
    # IX.W3 at bs = 1 (IX.145(h); IX.98(b), witness: the greatest fixed point above the least): R_n → a |
    # ⟨R_{n+1}⟩, shares 1/2, γ(a) = 1, the pass of R_n charged c^{-n}; at c = 4, 1.2419 < Γ̄(R_0) < 1.2420 and
    # 1.3598 < x^⊤(R_0) < 1.3600 (the enclosure proved in witness_passChain_pricingOutput_injective)
    return cn.CountableGrammar.chain(lambda n: [(0, 1, F(1, 2)), (1, c**-n, F(1, 2))])


def ends(c, N):
    # (h)'s kept sets: the whole row at R_n for n < N, a alone for n ≥ N; the tail stop charged min(1, c^{-n})
    return cn.rule_cut_ends(w3(c), 0, N, tsc=lambda n: min(F(1), c**-n), kept=lambda N, n: 2 if n < N else 1,
                            renormalised=True, promised=(cn.FAMILY,))


def test_w3_at_c4_the_two_ends_head_for_the_two_solved_charges():
    # IX.W3 at c = 4 through the rule cut: the lower end to Γ̄(R_0), the cut and the renormalised cut to x^⊤
    e = ends(F(4), 60)
    assert not e.is_bracket and e.hypotheses["charge floor"] == "unknown"
    assert 1.2419 < e.lower < 1.2420
    lo, hi = e.renormalised
    assert 1.3598 < lo <= hi <= e.upper < 1.3600
    assert not any("converges to Γ̄_sp" in c and "cut" in c for c in e.claims)


def test_w3_at_c4_the_rows_of_the_renormalised_cut():
    rows = cn.cut_rows(ends(F(4), 60), of="renormalised cut")
    d_lo, d_hi = rows.charge_per_node_kept
    assert d_lo <= 1 <= d_hi  # the charge per node at R_0 is one: both productions of R_0 are charged one
    a_lo, _ = rows.kept[0]  # the output of a at R_0: x(R_0)/2 at the renormalised cut, Γ̄(R_0)/2 < 0.6210 at Γ̄
    assert a_lo > F(6799, 10000) > F(6210, 10000)
    _, m_hi = rows.mean_kept[1]  # the entry (R_0, R_1): at Γ̄ it is 1 − Γ̄(R_0)/2 > 0.3790
    assert m_hi < F(3201, 10000) < F(3790, 10000)


def test_w3_at_c3_the_ends_stay_apart():
    seq = [ends(F(3), N) for N in (5, 20, 60)]
    assert all(a.lower <= b.lower + 1e-12 for a, b in itertools.pairwise(seq))  # IX.145(a): the lower ends increase
    assert all(b.upper <= a.upper + 1e-12 for a, b in itertools.pairwise(seq))  # IX.12(d): the cuts decrease
    for e in seq:
        lo, hi = e.renormalised
        assert e.lower <= hi and lo <= e.upper  # IX.145(b) at share scale one, tsc at most every kept charge
    assert seq[-1].renormalised[0] - seq[-1].lower > 0.05


def test_a_bracket_under_a_charge_floor():
    # IX.W3's skeleton at the unit charge (a floor, a share profile): the two ends close on Γ̄ = √2
    g = cn.CountableGrammar.chain(lambda n: [(0, 1, F(1, 2)), (1, 1, F(1, 2))], charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 50, tsc=1, kept=lambda N, n: 2 if n < N else 1, promised=(cn.FAMILY,))
    assert e.is_bracket and F(e.lower) ** 2 <= 2 <= F(e.upper) ** 2 and e.upper - e.lower < 1e-9


@pytest.mark.parametrize("N", [2, 10, 40])
def test_joint_bracket_with_infinitely_many_productions(N):
    # R_n → ⟨R_{n+1}⟩ (share 1/2) | t_k (k ≥ 1, share 2^{-(k+1)}), every charge one: Γ̄ = √2 at every rule
    def production(k):
        return (1, 1, F(1, 2)) if k == 0 else (0, 1, F(1, 2 ** (k + 1)))

    g = cn.CountableGrammar.chain(lambda n: cn.InfiniteRow(production, share_scale=1, tail_charge_bound=lambda k: 1),
                                  charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, N, tsc=1, n=N)
    assert e.is_bracket and F(e.lower) ** 2 <= 2 <= F(e.upper) ** 2
