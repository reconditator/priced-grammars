"""G11 — the bottom-up component solve equals the global solve.

Guarantee G11 (quoted):

    "The bottom-up component solve through the condensation equals the global solve."

(Chapter 2, I.26: (a) priced-in: solving the components in reverse topological order, each at its own shares with
the references to lower components priced in as constants, assembles to Γ̄_{gamma,m}; (b) "component-supplied" — a family that reads the solution below (IV.D6):
a family supplying each component's charge from the pricing below it gives a bottom-up pass that is well
defined and whose assembly is one solve at the assembled charge and shares, strictly positive and
subcritical.)

Checks (every battery shape, random charges 1e-3..1e3 and shares):
  * my own SCC decomposition and bottom-up solve (oracle.py: closure-based SCCs, per-component Picard+Newton
    with the lower components frozen as constants) equals my own global solve and the library's Γ̄;
  * my own classification of every component as acyclic / linear / branching equals the library's
    `Grammar.condensation` kinds, and the library's components are the same rule sets in a valid bottom-up
    order (callees before callers);
  * locality of the bottom-up pass: changing charges and shares of productions of rules NOT reachable from a
    component leaves that component's Γ̄ bit-for-bit unchanged;
  * a family that reads the solution below (IV.D6) (I.D14, I.26(b), I.22): a `ComponentCharge` family written here (charge on a
    component = 1 + 0.1 * its references' solved charge from the cut pricing strictly below, frozen at
    equal shares) is assembled by me bottom-up over my own cut skeleton; the library's charge equals it, its
    pricing equals my ONE solve of G_cut at the assembled charge and shares, and the cut law on G is
    proper, positive and subcritical; the same through `DiversityCharge`.
"""

import numpy as np
import oracle as O
import pytest

import scfg


def instance(g, seed):
    rng = np.random.default_rng(1200 + seed)
    return O.random_charge(g, rng), O.random_shares(g, rng, 1.5)


@pytest.mark.parametrize("seed", range(4))
def test_bottom_up_equals_global_equals_library(grammar, seed):
    g = grammar
    gamma, m = instance(g, seed)
    gbar_global = O.solve_fixed_point(g, gamma, m)
    gbar_bottom = O.solve_bottom_up(g, gamma, m)
    gbar_lib = g.price(charge=gamma, shares=m).solved_charge.array
    assert O.rel(gbar_bottom, gbar_global) < 1e-10
    assert O.rel(gbar_lib, gbar_bottom) < 1e-9
    assert O.rel(gbar_lib, gbar_global) < 1e-9


def test_bottom_up_equals_global_at_extreme_charges(grammar):
    g = grammar
    rng = np.random.default_rng(17)
    gamma, m = O.random_charge(g, rng, 1e-6, 1e6), O.random_shares(g, rng, 3.0)
    assert O.rel(O.solve_bottom_up(g, gamma, m), O.solve_fixed_point(g, gamma, m)) < 1e-8
    assert O.rel(g.price(charge=gamma, shares=m).solved_charge.array, O.solve_fixed_point(g, gamma, m)) < 1e-8


def test_condensation_matches_my_components_and_kinds(grammar):
    g = grammar
    mine = [(tuple(c), k) for c, k in O.components(g)]
    lib = [(tuple(sorted(c.rules)), c.kind) for c in g.condensation]
    assert sorted(mine) == sorted(lib)                                    # same components, same kinds
    # bottom-up: every rule a component references outside itself sits in an EARLIER component
    pos = {}
    for k, c in enumerate(g.condensation):
        for r in c.rules:
            pos[r] = k
    A = O.rule_graph(g)
    for r in range(len(g.n)):
        for s in np.flatnonzero(A[r]):
            assert pos[s] <= pos[r]


def test_kind_labels_for_the_named_shapes():
    from grammars import acyclic, branching, chain, mutual_linear, right_linear
    def kinds(g):
        return sorted(c.kind for c in g.condensation)
    assert kinds(right_linear()) == ["linear"]
    assert kinds(branching()) == ["branching"]
    assert kinds(acyclic()) == ["acyclic"] * 3
    assert kinds(mutual_linear()) == ["linear"]
    assert kinds(chain()) == ["acyclic", "branching", "linear"]


def test_component_solve_reads_only_what_is_below(grammar):
    """Locality of the bottom-up pass: perturb the charges and shares of every rule NOT reachable from a
    component; that component's Γ̄ does not change."""
    g = grammar
    rng = np.random.default_rng(19)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.0)
    Rch = O.reach_closure(O.rule_graph(g))
    gbar0 = g.price(charge=gamma, shares=m).solved_charge.array
    for r in range(len(g.n)):
        unreachable = ~Rch[r]
        if not unreachable.any():
            continue
        gamma2 = gamma.copy()
        sel = unreachable[g.prod_rule]
        gamma2[sel] *= rng.uniform(0.2, 5.0, sel.sum())
        wts = m.copy()
        wts[sel] *= rng.uniform(0.3, 3.0, sel.sum())
        m2 = O.normalise_shares(g, wts)                                   # whole rows scale together: rows outside sel unchanged
        gbar1 = g.price(charge=gamma2, shares=m2).solved_charge.array
        reach = Rch[r]
        assert O.rel(gbar1[reach], gbar0[reach]) < 1e-9


# ------------------------------------------------------------------------ component-supplied family
# I.D14 / I.26(b) / I.22. G_cut keeps every production, count and charge of G and deletes every reference that
# crosses a component boundary. A component-supplied family prices G_cut component by component: its charge on
# a component reads only the priced grammar STRICTLY BELOW (solved once, at equal shares, then frozen); the
# assembled result is ONE solve of G_cut at the assembled charge and the caller's shares; the cut law on G
# (P = m Γ̄^cut(R) / (n Γ̄^cut(p)), Γ̄^cut(p) = gamma(p) + sum of c_p(S) Γ̄^cut(S) over S in the component of R) is
# strictly positive and subcritical on G.
class BelowCharge(scfg.ComponentCharge):
    """gamma(p) = 1 + 0.1 * sum_S c_p(S) Γ̄(S) over the references of p that lie BELOW its component
    (Γ̄: the solved charges of the priced grammar below, as handed over by the solver)."""

    def of_component(self, grammar, component, below):
        gbar = np.nan_to_num(below.solved_charge, nan=0.0)
        rules = set(component)
        ps = [i for i, r in enumerate(grammar.prod_rule) if r in rules]
        return 1.0 + 0.1 * (grammar.C[ps] @ gbar)


def cut_matrix(g):
    """C_cut: the references of G with every reference crossing a component boundary deleted (my own)."""
    comp = np.zeros(len(g.n), dtype=int)
    for k, (c, _) in enumerate(O.components(g)):
        comp[c] = k
    same = comp[g.prod_rule][:, None] == comp[None, :]
    return np.where(same, g.C, 0.0), comp


def solve_cut(g, gamma, m):
    """One solve of G_cut at (gamma, m): the operator with C_cut in place of C (my own Picard + Newton)."""
    Cc, _ = cut_matrix(g)
    nR = len(g.n)
    x = np.zeros(nR)
    for _ in range(400):
        x = g.n / np.bincount(g.prod_rule, m / (gamma + Cc @ x), minlength=nR)
    for _ in range(100):
        gbar_prod = gamma + Cc @ x
        s = np.bincount(g.prod_rule, m / gbar_prod, minlength=nR)
        F = g.n / s - x
        if np.max(np.abs(F) / x) < 1e-15:
            break
        D = np.zeros((nR, nR))
        np.add.at(D, g.prod_rule, (m / gbar_prod ** 2)[:, None] * Cc)
        x = x + np.linalg.solve(np.eye(nR) - D * (g.n / s ** 2)[:, None], F)
    return x


def my_family_charge(g):
    """The family assembled bottom-up by me: per component, gamma on it reads the cut pricing strictly below
    (equal shares, frozen); then that component's cut system is solved. Returns (gamma, the solved charges below
    at equal shares)."""
    Cc, comp = cut_matrix(g)
    nR, nP = len(g.n), len(g.productions)
    gbar = np.zeros(nR)
    gamma = np.zeros(nP)
    for c, _ in O.components(g):
        inside = np.zeros(nR, dtype=bool)
        inside[c] = True
        ps = np.flatnonzero(inside[g.prod_rule])
        below = np.where(inside, 0.0, gbar)
        gamma[ps] = 1.0 + 0.1 * (g.C[ps] @ below)          # the references leaving the component, from below
        x = np.zeros(len(c))
        pr = np.searchsorted(c, g.prod_rule[ps])
        Ci = Cc[ps][:, c]
        for _ in range(5000):
            x = g.n[c] / np.bincount(pr, 1.0 / (gamma[ps] + Ci @ x), minlength=len(c))
        gbar[c] = x
    return gamma, gbar


@pytest.mark.parametrize("seed", range(3))
def test_component_supplied_charge_is_one_solve_of_the_cut_skeleton(grammar, seed):
    g = grammar
    rng = np.random.default_rng(23 + seed)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(charge=BelowCharge(), shares=m)
    gamma_mine, _ = my_family_charge(g)
    assert np.all(gamma_mine > 0) and np.all(p.charge.array > 0)               # the positivity condition
    assert O.rel(p.charge.array, gamma_mine) < 1e-7                            # assembled bottom-up, frozen at equal shares
    gbar_cut = solve_cut(g, p.charge.array, m)                                     # ONE solve of G_cut at the assembled charge
    assert O.rel(p.solved_charge.array, gbar_cut) < 1e-7
    Cc, _ = cut_matrix(g)
    gbar_prod = p.charge.array + Cc @ gbar_cut
    P = m * gbar_cut[g.prod_rule] / (g.n[g.prod_rule] * gbar_prod)
    assert O.rel(p.probabilities.array, P) < 1e-7                              # the cut law on G
    assert np.all(P > 0) and np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-10)
    assert O.rho(O.mean_matrix(g, P)) < 1.0                                    # subcritical on G (I.22), full references
    assert p.spectral_radius() < 1.0


def test_component_charge_is_frozen_at_equal_shares_whatever_the_shares(grammar):
    g = grammar
    rng = np.random.default_rng(29)
    a = g.price(charge=BelowCharge())
    b = g.price(charge=BelowCharge(), shares=O.random_shares(g, rng, 2.0))
    assert O.rel(a.charge.array, b.charge.array) < 1e-9


def test_family_positivity_condition_report(grammar):
    rep = scfg.check_family(BelowCharge(), [grammar])
    assert rep is not None
    assert BelowCharge.law_at_change == "re-based"


def test_diversity_charge_is_one_solve_of_the_cut_skeleton(grammar):
    """The reference family of the extension, through the same oracle: its assembled charge is positive and
    the pricing is one solve of G_cut at that charge, safe on G."""
    g = grammar
    rng = np.random.default_rng(31)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(charge=scfg.DiversityCharge(), shares=m)
    assert np.all(p.charge.array > 0)
    assert O.rel(p.solved_charge.array, solve_cut(g, p.charge.array, m)) < 1e-7
    P = p.probabilities.array
    assert np.all(P > 0) and np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-10)
    assert O.rho(O.mean_matrix(g, P)) < 1.0
