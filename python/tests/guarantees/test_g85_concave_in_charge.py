"""G85 -- the solved charge is concave and homogeneous in the charge; one adjoint solve bounds every re-charge.

Guarantee G85 (quoted):

    "At fixed shares the solved charge is concave and homogeneous in the charge, so one adjoint solve bounds it at every
    re-charge (I.48)."

I.48: (a) at every rule `γ ↦ Γ̄_{γ,m}(R)` is concave and homogeneous of degree one on the positive charges, so
`Γ̄_{γ+γ′} ≥ Γ̄_γ + Γ̄_{γ′}`, and `Σ_p γ(p) ∂_{γ(p)} Γ̄_{γ,m}(R) = Γ̄_{γ,m}(R)` (Euler); (b)
`∂Γ̄(R)/∂γ(p) = ((I − J)^{-1})(R, R_p) P(p|R_p) Γ̄(R_p)/Γ̄(p)` (`J` the solver Jacobian, I.D7), and for every positive
charge `γ′`, `Γ̄_{γ′,m}(R) ≤ Σ_p γ′(p) ∂Γ̄_{γ,m}(R)/∂γ(p)`. Both at a share vector and at unnormalised shares. Lean:
`PricedGrammars.Book.ChapterI.chargedLfp_concave_euler`, `PricedGrammars.Book.ChapterI.chargedLfp_le_adjoint`. Public
entries: `Grammar.price` (the solved charge at a share vector), `solve_calculus.sensitivity` (the adjoint solve: the
derivative along a direction of the charge is `Σ_p dγ(p) ∂Γ̄/∂γ(p)`), and the hand-built system
(`operator.global_system`, `solve.solve_system`) at unnormalised shares, which reach only such a system.

Oracles (independent): (i) my own fixed point of the charged operator (`oracle.solve_fixed_point`) at every charge
compared; (ii) my own solver Jacobian `J(R, S) = ∂Φ(x)(R)/∂x(S)` at the fixed point, written from the operator
`Φ(x)(R) = n_R / Σ_p m_p/γ_x(p)`, and its resolvent; (iii) central finite differences of the solves (the
pricing's or the system's), against my formula. Every battery
shape, at a share vector (log-normal spread 1 and 3) and at unnormalised shares (each row scaled by a factor in
[0.3, 3]), at pairs of charges drawn from three families through `charge.resolve` (the step charge, the unit charge, a
log-uniform fixed charge with ratios up to 1e6). NOT CHECKED: concavity on the whole convex set is checked on random
segments (three points each), and differentiability by the agreement of the derivative with finite differences, not
as a limit.
"""

from __future__ import annotations

import numpy as np
import oracle as O
import pytest

import scfg
from scfg import charge, operator, solve, solve_calculus


def charges_of(g, rng):
    """Three charges through `charge.resolve`: the step charge, the unit charge, a log-uniform fixed charge."""
    specs = (scfg.StepCharge(), scfg.UnitCharge(), O.random_charge(g, rng, 1e-3, 1e3))
    return [np.asarray(charge.resolve(s, g).values, dtype=float) for s in specs]


def shares_of(g, rng, kind):
    m = O.random_shares(g, rng, {"vector": 1.0, "wide": 3.0, "unnormalised": 1.0}[kind])
    if kind == "unnormalised":
        m = m * rng.uniform(0.3, 3.0, len(g.rules))[g.prod_rule]
    return m


def solved(g, gamma, m):
    """`Γ̄_{γ,m}`: through the pricing at a share vector, through the hand-built system at unnormalised shares."""
    if np.allclose(np.bincount(g.prod_rule, m), g.n, rtol=1e-12):
        return g.price(charge=gamma, shares=m).solved_charge.array
    x, _, _ = solve.solve_system(operator.global_system(g, gamma, m, cut=False))
    return x


def my_derivative(g, gamma, m, x):
    """`∂Γ̄(R)/∂γ(p)` (rules × productions) by I.48(b)'s formula, from my own Jacobian of `Φ` at `x`."""
    through = gamma + g.C @ x
    r = g.prod_rule
    P = m * x[r] / (g.n[r] * through)
    J = np.zeros((len(x), len(x)))
    np.add.at(J, r, (P * x[r] / through)[:, None] * g.C)  # ∂Φ(R)/∂x(S) = Σ_p P(p|R) c_p(S) Γ̄(R)/Γ̄(p)
    resolvent = np.linalg.inv(np.eye(len(x)) - J)
    return resolvent[:, r] * (P * x[r] / through)[None, :]


KINDS = ("vector", "wide", "unnormalised")


@pytest.mark.parametrize("kind", KINDS)
def test_concave_and_homogeneous_in_the_charge(grammar, kind):
    """I.48(a): on segments between charges of different families, `Γ̄` at the mixture is at least the mixture of the
    `Γ̄`s; `Γ̄_{aγ} = aΓ̄_γ` for `a` from 1e-3 to 1e3; `Γ̄_{γ+γ′} ≥ Γ̄_γ + Γ̄_{γ′}`; each solve against my own."""
    rng = np.random.default_rng([48, KINDS.index(kind), len(grammar.productions)])
    m = shares_of(grammar, rng, kind)
    family = charges_of(grammar, rng)
    values = {i: solved(grammar, g, m) for i, g in enumerate(family)}
    for i, g in enumerate(family):
        assert np.allclose(values[i], O.solve_fixed_point(grammar, g, m), rtol=1e-10)
        for a in (1e-3, 0.5, 7.0, 1e3):
            assert np.allclose(solved(grammar, a * g, m), a * values[i], rtol=1e-11)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for lam in (0.25, 0.5, 0.75):
            mix = solved(grammar, (1 - lam) * family[i] + lam * family[j], m)
            assert np.all(mix >= ((1 - lam) * values[i] + lam * values[j]) * (1 - 1e-12))
        assert np.all(solved(grammar, family[i] + family[j], m) >= (values[i] + values[j]) * (1 - 1e-12))


@pytest.mark.parametrize("kind", KINDS)
def test_euler_and_the_derivative(grammar, kind):
    """I.48(a) Euler and I.48(b)'s formula: my `(I − J)^{-1}(R, R_p) P(p|R_p) Γ̄(R_p)/Γ̄(p)` matches central finite
    differences of the solves in four coordinates, `Σ_p γ(p) ∂_pΓ̄ = Γ̄`, and (at a share vector)
    `solve_calculus.sensitivity` along every coordinate direction and along `γ` itself."""
    rng = np.random.default_rng([49, KINDS.index(kind), len(grammar.productions)])
    m = shares_of(grammar, rng, kind)
    for gamma in charges_of(grammar, rng):
        x = solved(grammar, gamma, m)
        D = my_derivative(grammar, gamma, m, x)
        assert np.allclose(D @ gamma, x, rtol=1e-10)
        for p in rng.choice(len(gamma), min(4, len(gamma)), replace=False):
            h = 1e-5 * gamma[p]
            up, down = gamma.copy(), gamma.copy()
            up[p] += h
            down[p] -= h
            fd = (solved(grammar, up, m) - solved(grammar, down, m)) / (2 * h)
            assert np.allclose(D[:, p], fd, rtol=1e-5, atol=1e-7 * x.max() / gamma[p])
        if kind != "unnormalised":
            priced = grammar.price(charge=gamma, shares=m)
            assert np.allclose(solve_calculus.sensitivity(priced, dgamma=gamma).array, x, rtol=1e-10)
            for p in range(min(len(gamma), 6)):
                e = np.zeros(len(gamma))
                e[p] = 1.0
                assert np.allclose(solve_calculus.sensitivity(priced, dgamma=e).array, D[:, p], rtol=1e-9,
                                   atol=1e-12 * x.max())


@pytest.mark.parametrize("kind", KINDS)
def test_one_adjoint_solve_bounds_every_recharge(grammar, kind):
    """I.48(b): for every positive charge `γ′`, `Γ̄_{γ′}(R) ≤ Σ_p γ′(p) ∂Γ̄_γ(R)/∂γ(p)` — the tangent at `γ`, one adjoint
    solve (`solve_calculus.sensitivity(priced, dgamma=γ′)` at a share vector, my formula at unnormalised shares) —
    at re-charges by every family and by random factors from 1e-2 to 1e2; equality along the ray `γ′ = aγ`."""
    rng = np.random.default_rng([50, KINDS.index(kind), len(grammar.productions)])
    m = shares_of(grammar, rng, kind)
    family = charges_of(grammar, rng)
    for gamma in family:
        x = solved(grammar, gamma, m)
        D = my_derivative(grammar, gamma, m, x)
        priced = grammar.price(charge=gamma, shares=m) if kind != "unnormalised" else None
        others = family + [gamma * np.exp(rng.uniform(-np.log(100), np.log(100), len(gamma))) for _ in range(4)]
        for g2 in others:
            tangent = D @ g2
            if priced is not None:
                assert np.allclose(solve_calculus.sensitivity(priced, dgamma=g2).array, tangent, rtol=1e-9)
            assert np.all(solved(grammar, g2, m) <= tangent * (1 + 1e-10))
        assert np.allclose(D @ (3.0 * gamma), solved(grammar, 3.0 * gamma, m), rtol=1e-10)
