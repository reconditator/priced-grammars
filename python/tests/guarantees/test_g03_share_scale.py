"""G3 -- the share at a share scale is the root choice of a unit of charge discounted by depth (II.57).

Guarantee G3 (quoted):

    "The solved charge `Γ̄` is the expected charge of a derivation under the pricing output"

    "At a strictly positive proper law `Q` and a share scale `𝔰` above its spectral radius, the read-off's share `m′_p/n_R` is a
    root choice, read and never installed (II.57): where the spectral radius is at most one, a derivation with one node
    marked, given its probability times the marked node's charge times `𝔰^{−depth}`, has total mass `𝔰` times the
    discounted expected charge, and under the normalised mass the root applies `p` with probability `m′_p/n_R`; at every
    such law and `𝔰` above one it is the probability that the root of a charge-pointed derivation of the grammar thinned to
    retention `1/𝔰` applies a production over `p`; as `𝔰` grows it tends to the charge paid at the root,
    `Q(p|R)γ(p)/d^γ_Q(R)` with … the charge per node of `Q`, and as `𝔰` falls to the spectral radius, at a rule of a cyclic
    component of that spectral radius, to the size-biased production law."

Lean: `PricedGrammars.Book.ChapterII.tsum_discountedPointedMass`,
`PricedGrammars.Book.ChapterII.tsum_discountedPointedMass_rootApplies`, `PricedGrammars.Book.ChapterII.thinned_chargePointed_rootApplies`,
`PricedGrammars.Book.ChapterII.tendsto_shareScaleReadOff_div_n_atTop`,
`PricedGrammars.Book.ChapterII.tendsto_shareScaleReadOff_div_n_sizeBiasedLaw`. Public entry: `scfg.dial.read_off_at_scale`,
`scfg.dial.thinned_skeleton`, `scfg.dial.thinned_law`.

Oracles (independent): (i) on an acyclic grammar, EVERY derivation enumerated by my own recursion with the depth of each
node, the discounted pointed mass summed exactly; (ii) at safe and critical laws on the battery, the branching process of
the law simulated generation by generation (my own multinomial draws, 20000 trees, truncated where `𝔰^{−depth}` is below
`1e-9`), the discounted charge per tree and per root production within 5 standard errors (Monte Carlo: NARROWER than the
identity, a finite sample); (iii) for (b), the charge-pointed root mass `Q^thin(p, A)·Γ̄(p, A)/Γ̄(R)` of II.51(a) on `G^thin`, by my own
solve of the thinned law's expected charges (a reading: the thinned law is never installed, I.D24). Laws of every phase and four charge families, as in `test_g105_dial.py`.
"""

import itertools
import math

import numpy as np
import oracle as O
import pytest
from test_g105_dial import CHARGES, charge_spec, gamma_of, law_at_radius

import scfg
from grammars import acyclic
from scfg import dial

TREES = 20_000


def simulate(g, Q, gamma, s, root, n, seed):
    """`(X, first)`: per tree of the branching process of `Q` from `root`, `X = Σ_u γ(p_u) 𝔰^{−depth(u)}` and the root's
    production. Generation by generation, every individual draws its production from its rule's row (my own)."""
    rng = np.random.default_rng(seed)
    nR = len(g.rules)
    rows = [np.flatnonzero(g.prod_rule == R) for R in range(nR)]
    C = np.asarray(g.C, dtype=np.int64)
    first = rng.choice(rows[root], size=n, p=Q[rows[root]])
    X = gamma[first].astype(float)
    pop = C[first].copy()
    depth = 1
    while pop.any() and s ** (-depth) > 1e-9:
        new = np.zeros_like(pop)
        for R in range(nR):
            k = pop[:, R]
            if not k.any():
                continue
            counts = rng.multinomial(k, Q[rows[R]])  # trees × productions of R
            X += s ** (-depth) * (counts @ gamma[rows[R]])
            new += counts @ C[rows[R]]
        pop, depth = new, depth + 1
    return X, first


@pytest.mark.parametrize("phase", ("safe", "critical"))
@pytest.mark.parametrize("kind", CHARGES)
def test_discounted_pointed_mass_and_root_choice_by_simulation(grammar, kind, phase):
    """II.57(a): at `ρ ≤ 1`, `𝔼[Σ_u γ(p_u)𝔰^{−depth(u)}] = 𝔰Γ̄^{γ,𝔰}_Q(R)` and the part with the root at `p` is
    `Q(p|R)Γ̄^{γ,𝔰}_Q(p)`, so the root applies `p` with probability `m′_p/n_R` (simulated, 5 SE; the start rule)."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_at_radius(g, {"safe": 0.6, "critical": 1.0}[phase])
    if Q is None:
        pytest.skip("no strictly positive law of this radius on this shape (I.42(c))")
    gamma = gamma_of(g, spec)
    R = g.start_index
    here = np.flatnonzero(g.prod_rule == R)
    for s in (1.5, 2.5):
        X, first = simulate(g, Q, gamma, s, R, TREES, seed=[17, int(10 * s), len(g.productions)])
        y = dial.discounted_expected_charge(g, Q, s, spec)
        assert abs(X.mean() - s * y[R]) <= 5 * X.std(ddof=1) / math.sqrt(TREES)
        through = dial.discounted_expected_charge_through(g, Q, s, spec)
        m = dial.read_off_at_scale(g, Q, s, spec)
        assert np.allclose(Q[here] * through[here] / (s * y[R]), m[here] / g.n[R], rtol=1e-10)
        for p in here:
            part = X * (first == p)
            assert abs(part.mean() - Q[p] * through[p]) <= 5 * part.std(ddof=1) / math.sqrt(TREES) + 1e-12


def derivations(g, R):
    """`[(probability factors as production indices, [(production, depth)])]` for every derivation from `R` of an acyclic
    grammar, by my own recursion."""
    out = []
    for p in np.flatnonzero(g.prod_rule == R):
        kids = [S for S in range(len(g.rules)) for _ in range(int(g.C[p, S]))]
        for combo in itertools.product(*[derivations(g, S) for S in kids]):
            nodes = [(p, 0)] + [(q, k + 1) for sub in combo for q, k in sub]
            out.append(nodes)
    return out


@pytest.mark.parametrize("which", ("battery", "deeper"))
@pytest.mark.parametrize("kind", CHARGES)
def test_discounted_pointed_mass_exactly_on_an_acyclic_grammar(kind, which):
    """II.57(a) exactly: on an acyclic grammar every derivation is enumerated; `Σ_τ Q(τ) Σ_u γ(p_u)𝔰^{−depth(u)}` is
    `𝔰Γ̄^{γ,𝔰}_Q(R)` at every rule and every `𝔰 > 0` (here `ρ = 0`), and the root-`p` part over the total is `m′_p/n_R`."""
    g = acyclic() if which == "battery" else scfg.Grammar.from_text('S -> A B | "c" | B\nA -> "a" | B B\nB -> "b1" | D | "b3"\nD -> "x" | "y"')
    spec = charge_spec(g, kind)
    gamma = gamma_of(g, spec)
    Q = O.normalise_shares(g, np.exp(np.random.default_rng(4).normal(0, 1, len(g.productions)))) / g.n[g.prod_rule]
    for s in (0.4, 1.0, 3.0):
        y = dial.discounted_expected_charge(g, Q, s, spec)
        m = dial.read_off_at_scale(g, Q, s, spec)
        for R in range(len(g.rules)):
            total, by_root = 0.0, np.zeros(len(g.productions))
            for nodes in derivations(g, R):
                prob = math.prod(Q[q] for q, _ in nodes)
                mass = prob * sum(gamma[q] * s ** (-k) for q, k in nodes)
                total += mass
                by_root[nodes[0][0]] += mass
            assert total == pytest.approx(s * y[R], rel=1e-12)
            here = np.flatnonzero(g.prod_rule == R)
            assert np.allclose(by_root[here] / total, m[here] / g.n[R], rtol=1e-12)


@pytest.mark.parametrize("phase", ("safe", "critical", "super"))
@pytest.mark.parametrize("kind", CHARGES)
def test_every_law_through_the_thinned_grammar(grammar, kind, phase):
    """II.57(b): at every law (supercritical included) and `𝔰 > max(1, ρ)`, the root choice of a charge-pointed derivation
    of the thinned law, summed over the kept sets of `p`, is `m′_p/n_R` at every rule. Only finite derivations are read:
    the thinned law is safe (its expected charges are finite)."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_at_radius(g, {"safe": 0.6, "critical": 1.0, "super": 1.3}[phase])
    if Q is None:
        pytest.skip("no strictly positive law of this radius on this shape (I.42(c))")
    gamma = gamma_of(g, spec)
    rho = O.rho(O.mean_matrix(g, Q))
    th = dial.thinned_skeleton(g)
    G = th.grammar
    lifted = th.lift(gamma)
    for s in (max(1.0, rho) + 0.2, 3.0 * max(1.0, rho)):
        Qt = dial.thinned_law(th, Q, s)
        expected = O.expected_charge_of_law(G, lifted, Qt)  # finite: the thinned law is safe
        through = lifted + G.C @ expected
        m = dial.read_off_at_scale(g, Q, s, spec)
        for R, name in enumerate(g.rules):
            Rt = G.rule_index(name)
            mass = np.where(G.prod_rule == Rt, Qt * through, 0.0)  # II.51(a): the root-(p, A) charge-pointed mass
            summed = th.forget(mass / expected[Rt])
            here = np.flatnonzero(g.prod_rule == R)
            assert np.allclose(summed[here], m[here] / g.n[R], rtol=1e-8)


@pytest.mark.parametrize("phase", ("safe", "critical", "super"))
@pytest.mark.parametrize("kind", CHARGES)
def test_the_two_ends_of_the_root_choice(grammar, kind, phase):
    """II.57(c): as `𝔰 → ∞` the root choice `m′_p/n_R` tends to `Q(p|R)γ(p)/d(R)` (distance falling like `1/𝔰`); as `𝔰 ↓ ρ`,
    at a rule of a component of radius `ρ`, to `Q^sb_C(p|R)` (distance falling like `𝔰 − ρ`)."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_at_radius(g, {"safe": 0.6, "critical": 1.0, "super": 1.3}[phase])
    if Q is None:
        pytest.skip("no strictly positive law of this radius on this shape (I.42(c))")
    gamma = gamma_of(g, spec)
    r = g.prod_rule
    d = np.bincount(r, Q * gamma, minlength=len(g.rules))
    paid = Q * gamma / d[r]
    err = [np.max(np.abs(dial.read_off_at_scale(g, Q, s, spec) / g.n[r] - paid)) for s in (1e3, 1e5)]
    assert err[1] <= err[0] / 50 + 1e-12
    M = O.mean_matrix(g, Q)
    rho = O.rho(M)
    for c in g.condensation:
        C = np.array(c.rules)
        if not (c.cyclic and O.rho(M[np.ix_(C, C)]) > rho * (1 - 1e-9)):
            continue
        on = np.isin(r, C)
        sb = dial.size_biased_law(g, Q, int(C[0]))
        err = [np.max(np.abs(dial.read_off_at_scale(g, Q, rho + h, spec)[on] / g.n[r][on] - sb[on])) for h in (1e-3, 1e-5)]
        assert err[1] <= err[0] / 20 + 1e-9
