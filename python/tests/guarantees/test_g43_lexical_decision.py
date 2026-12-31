"""G43 - certified decisions under sampling; at a lexical rule the plug-in reproduces the token frequencies.

Guarantee G43 (quoted):

    "Certified decisions under sampling: a visit-level confidence box on an external environment turned into a
    three-way decision (on the box's event, of probability at least `1 − δ`: import, the environment being subcritical
    and its share vector enclosed; refuse as supercritical, under the capped protocol; or abstain, as at every
    critical environment); at a lexical rule the plug-in estimate reproduces the token frequencies at any charge, an
    unseen token being a mask."

(VI.10 for the lexical rule; VI.11-VI.13 for the box and the decision.)

Tested: the LEXICAL clause (VI.10). A lexical rule L has productions p_t that each emit one token and reference no
rule, with token charges u(t) = gamma(p_t) > 0 (any charge). With corpus counts count(t), N_L = sum count(t) > 0:
  (a) when every count(t) > 0 the plug-in shares are m_t = n_L count(t) u(t) / sum_t' count(t') u(t'), the pricing output
      on L is the frequency count(t)/N_L at EVERY charge, and Γ̄(L) is the expected token charge under the corpus,
      sum count(t) u(t) / N_L (the re-priced grammar's solved charge, by my own solver);
  (b) a token with zero count is a mask (share 0, frequency 0): the closed share vector of (a) with that token dropped;
      the re-priced grammar prices the rest at their frequencies.
Checked on every battery shape that has a lexical rule with two or more productions, at random charges
(1e-2..1e2), and on a hand-built grammar with explicit token counts.
VI.12's last clause (the share enclosure): "interval propagation of 𝔪_x[q] over q ∈ 𝔹_R and x in the bracket
[(Φ^dn)^k(0), u] (at a fixed x the extremes of a production's share lie at threshold rows, at most n_R sorted
patterns for each end) encloses χ_γ^{-1}(Q^env)" (Lean: PricedGrammars.Book.ChapterVI.expectedChargeCorner_transfer_of_rowsInBox). Checked on
`scfg.estimation.decide` (capped protocol, seeded draws of a known subcritical environment, δ = 1e-3):
  (c) the enclosure `share_lower <= share_upper` CONTAINS the environment's own share vector χ_γ⁻¹(Q^env) (my inverse
      chart at my fixed point), the imported shares of the frequencies, and every value of the share map n_R q_p γ_x(p) /
      Σ q γ_x at random rows q of the box (my sampler) and x at random points of the reported bracket (my γ_x); on
      S -> S S | "a" it matches my closed form of the two-production interval propagation (the share of S -> S S is
      increasing in q_0: its extremes sit at the ends of the feasible q_0 interval, against γ_x read at the
      bracket's opposite ends) to 1e-9; the enclosure narrows as the expansions grow (2000 vs 20000 derivations).
NOT TESTED HERE: the refusal and abstention arms of VI.13 (tested in tests/test_estimation.py).
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import Derivation


def _lexical_rules(g):
    out = []
    for r, ix in enumerate(L.rows_of(g)):
        if len(ix) >= 2 and all(g.C[p].sum() == 0 for p in ix):
            out.append(r)
    return out


def _check_lexical(g, trees, gamma):
    cnt = L.counts_of(g, trees)
    fit = scfg.estimate(g, trees, charge=gamma)
    rho, P = L.own_rho_of_priced(fit.priced)
    gr = fit.priced.grammar
    gbar = O.solve_fixed_point(gr, fit.priced.charge.array, fit.priced.shares.array)
    pos = {int(i): j for j, i in enumerate(fit.kept)}
    for r in _lexical_rules(g):
        ix = L.rows_of(g)[r]
        NL = cnt[ix].sum()
        if NL == 0:
            continue
        m = fit.shares.array[ix]
        u = gamma[ix]
        assert m == pytest.approx(g.n[r] * cnt[ix] * u / (cnt[ix] @ u), rel=1e-9, abs=1e-12)
        for i in ix:
            if cnt[i] == 0:
                assert fit.shares.array[i] == 0.0
                assert (g.rules[r], int(g.productions[i].index)) in fit.masked
            else:
                assert P[pos[int(i)]] == pytest.approx(cnt[i] / NL, rel=1e-8)
        rr = gr.rule_index(g.rules[r])
        assert gbar[rr] == pytest.approx(cnt[ix] @ u / NL, rel=1e-8)


@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("n", [3, 30, 400])
def test_lexical_rules_reproduce_frequencies_at_any_charge(grammar, seed, n):
    g = grammar
    if not _lexical_rules(g):
        pytest.skip("no lexical rule with two or more productions on this shape")
    inst = L.thin(g, seed=seed + 1)
    trees, _, _ = L.draw_corpus(g, inst.P, n, 50 + seed, inst.gamma)
    rng = np.random.default_rng(seed)
    gam = O.random_charge(g, rng, 1e-2, 1e2)
    _check_lexical(g, trees, gam)


def test_hand_built_token_counts_and_a_masked_token():
    g = scfg.Grammar.from_text('S -> "(" S ")" | L\nL -> "x" | "y" [cost=2] | "z" [cost=0.5] | "w" [cost=7]')
    _, S1 = g.production("S", 0), g.production("S", 1)
    Ls = [g.production("L", i) for i in range(4)]
    def leaf(i):
        return Derivation(S1, (Derivation(Ls[i]),))

    def corpus(counts):
        return [leaf(i) for i, c in enumerate(counts) for _ in range(c)]

    rng = np.random.default_rng(0)
    for counts in ([5, 2, 3, 9], [4, 0, 7, 0], [1, 1, 1, 1]):
        trees = corpus(counts)
        gam_a = O.random_charge(g, rng, 1e-2, 1e2)
        gam_b = O.random_charge(g, rng, 1e-2, 1e2)
        outs = []
        for gam in (gam_a, gam_b):
            _check_lexical(g, trees, gam)
            fit = scfg.estimate(g, trees, charge=gam)
            _, P = L.own_rho_of_priced(fit.priced)
            outs.append(P)
            seen = [i for i, c in enumerate(counts) if c]
            assert (len(counts) - len(seen) == 0) or any(k[0] == "L" for k in fit.masked)
        assert np.allclose(outs[0], outs[1], atol=1e-10)  # the output is the frequencies, whatever the charge
    # zero counts: a token never seen is a mask, not a small positive share
    fit = scfg.estimate(g, corpus([4, 0, 7, 0]))
    assert {k for k in fit.masked if k[0] == "L"} == {("L", 1), ("L", 3)}


def _capped_counts(g, rows, N, vcap, seed):
    """My capped protocol: N derivations of the law `rows`, at most vcap expansions each, breadth first."""
    rng = np.random.default_rng(seed)
    cnt = np.zeros(len(g.productions))
    by_rule = {r: np.flatnonzero(g.prod_rule == k) for k, r in enumerate(g.rules)}
    for _ in range(N):
        queue, used = [g.start], 0
        while queue and used < vcap:
            k = by_rule[queue.pop(0)]
            j = k[rng.choice(len(k), p=rows[k] / rows[k].sum())]
            cnt[j] += 1
            used += 1
            queue += list(g.productions[j].refs)
    return cnt


def _random_box_row(rng, low, high):
    for _ in range(1000):
        q = rng.uniform(low, high)
        q = q / q.sum()
        if np.all(q >= low) and np.all(q <= high):
            return q
    return None


ENVIRONMENTS = [
    ('S -> S S | "a"', np.array([0.3, 0.7]), None),
    ('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"', np.array([0.3, 0.7, 0.2, 0.5, 0.3]), np.array([1.0, 0.5, 2.0, 1.0, 0.7])),
]


@pytest.mark.parametrize("text,rows,charge", ENVIRONMENTS)
def test_the_share_enclosure_contains_the_environment_and_the_box(text, rows, charge):
    from scfg.estimation import decide
    g = scfg.Grammar.from_text(text)
    gamma = np.ones(len(rows)) if charge is None else charge
    d = decide(g, _capped_counts(g, rows, 4000, 60, 1), scfg.UnitCharge() if charge is None else charge, 1e-3)
    assert d.verdict == "import"
    lo, hi = d.share_lower.array, d.share_upper.array
    assert np.all(lo <= hi) and np.all(lo >= 0) and np.all(hi <= g.n[g.prod_rule])
    env_shares = O.read_off(g, gamma, rows)                              # my chart read-off of the environment
    assert np.all(lo <= env_shares * (1 + 1e-12)) and np.all(env_shares <= hi * (1 + 1e-12))
    imported = d.priced.shares.array
    assert np.all(lo <= imported * (1 + 1e-12)) and np.all(imported <= hi * (1 + 1e-12))
    rng = np.random.default_rng(3)
    x_lo, x_hi = d.expected_charge_lower.array, d.expected_charge_upper.array
    for _ in range(200):                                                      # the map over the box and the bracket
        x = rng.uniform(x_lo, x_hi)
        through = gamma + g.C @ x
        for ix in L.rows_of(g):
            q = _random_box_row(rng, d.box.low[ix], d.box.high[ix])
            if q is None:
                continue
            share = len(ix) * q * through[ix] / (q @ through[ix])
            assert np.all(lo[ix] <= share * (1 + 1e-12)) and np.all(share <= hi[ix] * (1 + 1e-12))


def test_the_share_enclosure_matches_the_two_production_closed_form_and_narrows():
    from scfg.estimation import decide
    g = scfg.Grammar.from_text('S -> S S | "a"')
    rows = np.array([0.3, 0.7])
    widths = []
    for N in (2000, 20000):
        d = decide(g, _capped_counts(g, rows, N, 60, 2), scfg.UnitCharge(), 1e-3)
        assert d.verdict == "import"
        lo_q, hi_q = d.box.low, d.box.high
        t_min, t_max = max(lo_q[0], 1 - hi_q[1]), min(hi_q[0], 1 - lo_q[1])
        x_lo, x_hi = d.expected_charge_lower["S"], d.expected_charge_upper["S"]
        a_lo, a_hi = 1 + 2 * x_lo, 1 + 2 * x_hi                               # γ_x(S -> S S) at the bracket's ends
        up0 = 2 * t_max * a_hi / (t_max * a_hi + (1 - t_max) * 1.0)
        dn0 = 2 * t_min * a_lo / (t_min * a_lo + (1 - t_min) * 1.0)
        assert d.share_upper[("S", 0)] == pytest.approx(up0, rel=1e-9) and d.share_upper[("S", 0)] >= up0 * (1 - 1e-15)
        assert d.share_lower[("S", 0)] == pytest.approx(dn0, rel=1e-9) and d.share_lower[("S", 0)] <= dn0 * (1 + 1e-15)
        assert d.share_upper[("S", 1)] == pytest.approx(2 - dn0, rel=1e-9)
        widths.append(d.share_upper[("S", 0)] - d.share_lower[("S", 0)])
    assert widths[1] < widths[0]


def test_the_share_enclosure_at_a_cut_pricing():
    """VI.12 at a component-supplied charge (C2): γ_x reads the in-component references only (my mask from my
    reachability), and the enclosure contains the imported shares (read off by the chart of G_cut at the frozen charge)
    and the share map at random rows of the box and points of the bracket (component-relative values: the shares are
    invariant under each component's scale)."""
    from scfg.estimation import decide
    from scfg.families import DiversityCharge
    g = scfg.Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    p = g.price(charge=DiversityCharge())
    rows = p.probabilities.array
    d = decide(g, _capped_counts(g, rows, 6000, 60, 4), DiversityCharge(), 1e-3)
    assert d.verdict == "import" and d.priced.cut
    lo, hi = d.share_lower.array, d.share_upper.array
    imported = d.priced.shares.array
    assert np.all(lo <= imported * (1 + 1e-12)) and np.all(imported <= hi * (1 + 1e-12))
    Rch = O.reach_closure(O.rule_graph(g))
    same = Rch & Rch.T                                                        # S in the component of R
    C_cut = g.C * same[g.prod_rule]
    gamma = p.charge.array
    rng = np.random.default_rng(5)
    x_lo, x_hi = d.expected_charge_lower.array, d.expected_charge_upper.array
    for _ in range(200):
        x = rng.uniform(x_lo, x_hi)
        through = gamma + C_cut @ x
        for ix in L.rows_of(g):
            q = _random_box_row(rng, d.box.low[ix], d.box.high[ix])
            if q is None:
                continue
            share = len(ix) * q * through[ix] / (q @ through[ix])
            assert np.all(lo[ix] <= share * (1 + 1e-9)) and np.all(share <= hi[ix] * (1 + 1e-9))
