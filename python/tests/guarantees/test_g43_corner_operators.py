"""G43 - the corner operators as a public reading (VI.12, VI.12′; Lean: PricedGrammars.Book.ChapterVI.expectedChargeCorner_transfer_of_rowsInBox, PricedGrammars.Book.ChapterVI.expectedChargeCornerDn_attained).

Guarantee G43 (quoted):

    "Certified decisions under sampling: a visit-level confidence box on an external environment turned into a
    three-way decision (on the box's event, of probability at least `1 − δ`: import, the environment being subcritical
    and its share vector enclosed; refuse as supercritical, under the capped protocol; or abstain, as at every
    critical environment); at a lexical rule the plug-in estimate reproduces the token frequencies at any charge, an
    unseen token being a mask."

`estimation.corner_operators(grammar, box, charge)` hands back `Φ^up`, `Φ^dn`, `M_up`, `M_dn` on a box from
`visit_box`, and `share_enclosure` the interval propagation of the share map. Checked against rows drawn inside the
box (my sampler) and laws `Q` whose rows lie in it:
  * `M_dn ≤ M_Q ≤ M_up` and `Φ^dn(x) ≤ Φ_Q(x) ≤ Φ^up(x)` at random `x ≥ 0`, for 300 rows of the box; each corner is
    attained by a vertex of the box row (the oracle's brute-force maximum over the box's vertices, 1e-12);
  * `Φ^up`, `Φ^dn` are monotone;
  * for a subcritical `Q` in the box, `(Φ^dn)^k(0) ≤ Γ̄^γ_Q` for every k, and `Γ̄^γ_Q ≤ u` for a `u` with
    `Φ^up(u) ≤ u` (found by iterating `Φ^up` down from the matrix arm's vector); the share enclosure over
    `[(Φ^dn)^k(0), u]` holds `χ_γ⁻¹(Q)`.
"""

import itertools

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from scfg.estimation import corner_operators, share_enclosure, visit_box

CASES = [
    ('S -> S S | "a"', np.array([0.3, 0.7]), 1500),
    ('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"', np.array([0.3, 0.7, 0.2, 0.5, 0.3]), 3000),
]


def _box_vertices(low, high):
    """The vertices of {q : low ≤ q ≤ high, Σ q = 1}: all coordinates at a bound but one."""
    k = len(low)
    out = []
    for free in range(k):
        for pattern in itertools.product(*[(low[j], high[j]) for j in range(k) if j != free]):
            q = np.zeros(k)
            q[[j for j in range(k) if j != free]] = pattern
            q[free] = 1.0 - sum(pattern)
            if low[free] - 1e-12 <= q[free] <= high[free] + 1e-12:
                out.append(q)
    return out


def _row_in(rng, low, high):
    for _ in range(2000):
        q = rng.uniform(low, high)
        q = q / q.sum()
        if np.all(q >= low) and np.all(q <= high):
            return q
    return None


@pytest.mark.parametrize("text,rows,N", CASES)
def test_corners_bound_every_law_of_the_box_and_are_attained(text, rows, N):
    g = scfg.Grammar.from_text(text)
    rng = np.random.default_rng(1)
    box = visit_box(g, np.round(rows * N), 0.05)
    c = corner_operators(g, box, scfg.UnitCharge())
    gamma = np.ones(len(g.productions))
    C = g.C
    Mup, Mdn = c.M_up, c.M_dn
    for _ in range(300):
        Q = np.concatenate([_row_in(rng, box.low[ix], box.high[ix]) for ix in L.rows_of(g)])
        MQ = O.mean_matrix(g, Q)
        assert np.all(Mdn <= MQ + 1e-12) and np.all(Mup + 1e-12 >= MQ)
        x = rng.uniform(0, 5, len(g.rules))
        phiQ = np.bincount(g.prod_rule, Q * (gamma + C @ x), minlength=len(g.rules))
        assert np.all(c.phi_dn(x) <= phiQ + 1e-12) and np.all(phiQ <= c.phi_up(x) + 1e-12)
        y = x + rng.uniform(0, 1, len(x))
        assert np.all(c.phi_up(x) <= c.phi_up(y) + 1e-12) and np.all(c.phi_dn(x) <= c.phi_dn(y) + 1e-12)
    x = rng.uniform(0, 5, len(g.rules))
    for R, ix in enumerate(L.rows_of(g)):
        values = [q @ (gamma + C @ x)[ix] for q in _box_vertices(box.low[ix], box.high[ix])]
        assert c.phi_up(x)[R] == pytest.approx(max(values), abs=1e-12)
        assert c.phi_dn(x)[R] == pytest.approx(min(values), abs=1e-12)
        for S in range(len(g.rules)):
            col = [q @ C[ix, S] for q in _box_vertices(box.low[ix], box.high[ix])]
            assert Mup[R, S] == pytest.approx(max(col), abs=1e-12)
            assert Mdn[R, S] == pytest.approx(min(col), abs=1e-12)


@pytest.mark.parametrize("text,rows,N", CASES)
def test_brackets_and_the_share_enclosure(text, rows, N):
    g = scfg.Grammar.from_text(text)
    box = visit_box(g, np.round(rows * N), 0.05)
    c = corner_operators(g, box)  # the step charge
    gamma = c.gamma
    u = np.linalg.solve(np.eye(len(g.rules)) - c.M_up, c.phi_up(np.zeros(len(g.rules))))
    assert np.all(u > 0)
    for _ in range(30):
        u = c.phi_up(u)
    u = u * (1 + 1e-9)
    assert c.is_upper(u)
    rng = np.random.default_rng(4)
    for _ in range(50):
        Q = np.concatenate([_row_in(rng, box.low[ix], box.high[ix]) for ix in L.rows_of(g)])
        m = O.read_off(g, gamma, Q)
        gbar = O.solve_fixed_point(g, gamma, m)
        for k in (1, 3, 10, 40):
            assert np.all(c.lower_bracket(k) <= gbar * (1 + 1e-10))
        assert np.all(gbar <= u * (1 + 1e-10))
        lo, hi = c.share_enclosure(c.lower_bracket(40), u)
        assert np.all(lo <= m * (1 + 1e-10)) and np.all(m <= hi * (1 + 1e-10))
    lo2, hi2 = share_enclosure(g, gamma, box, c.lower_bracket(40), u)
    assert np.array_equal(lo, lo2) and np.array_equal(hi, hi2)
