"""Independent oracles for the measurement tests: the derivation law enumerated, and light pricings.

`enumerate_law` lists every derivation from a rule up to a size, with its probability as the product of
the pricing output over its nodes (II.D2), by a direct recursion over sizes and child-size
compositions. It calls no measurement routine, so a quantity summed over its list is an independent
check of the formula that computes it in closed form. `light_shares` gives a pricing whose stays are
rare, so that the list up to a modest size carries all but a negligible tail of the mass.
"""

from __future__ import annotations

import itertools
import math
from functools import cache

import numpy as np

from scfg import Derivation, graph


def light_shares(g, stay=1e-3):
    """Shares that make the law nearly finite: every production that descends the productivity
    stages (each rule it references finishes at an earlier stage than its own, I.2) at relative
    weight one, every other at `stay`; rows summing to `n_R`."""
    depth, _ = graph.productivity(g.C, g.prod_rule, len(g.rules))
    descends = np.array([
        all(depth[g.rule_positions[r]] < depth[g.prod_rule[k]] for r in p.refs)
        for k, p in enumerate(g.productions)
    ])
    weight = np.where(descends, 1.0, stay)
    total = np.bincount(g.prod_rule, weight)
    return weight * g.n[g.prod_rule] / total[g.prod_rule]


def random_shares(g, seed):
    """A share vector with entries drawn uniformly in `[0.2, 1]`, rows rescaled to `n_R`."""
    rng = np.random.default_rng(seed)
    m = rng.uniform(0.2, 1.0, len(g.productions))
    total = np.bincount(g.prod_rule, m)
    return m * g.n[g.prod_rule] / total[g.prod_rule]


def enumerate_law(priced, rule=None, max_size=12, max_count=200_000):
    """`[(derivation, probability)]` for every derivation from `rule` of size at most `max_size`.

    Raises if the list would pass `max_count` (the caller then lowers `max_size`).
    """
    g = priced.grammar
    P = {p.key: priced.probabilities[p.key] for p in g.productions}
    prods = {name: g.rule(name) for name in g.rules}
    count = [0]

    @cache
    def trees(name, n):
        out = []
        for prod in prods[name]:
            refs = prod.refs
            if not refs:
                if n == 1:
                    out.append((Derivation(prod), P[prod.key]))
                continue
            for sizes in _compositions(n - 1, len(refs)):
                parts = [trees(r, k) for r, k in zip(refs, sizes)]
                if any(not part for part in parts):
                    continue
                for combo in itertools.product(*parts):
                    prob = P[prod.key] * math.prod(pr for _, pr in combo)
                    out.append((Derivation(prod, tuple(d for d, _ in combo)), prob))
                    count[0] += 1
                    if count[0] > max_count:
                        raise RuntimeError("enumeration too large; lower max_size")
        return tuple(out)

    start = g.start if rule is None else rule
    return [item for n in range(1, max_size + 1) for item in trees(start, n)]


def _compositions(total, parts):
    """Every tuple of `parts` positive integers summing to `total`."""
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def probability(priced, derivation):
    """`Π_u P(p_u|R_u)`, from the pricing output."""
    return math.prod(priced.probabilities[node.production.key] for node in derivation.nodes())


def size_stratum_sums(priced, beta, max_size, rule=None):
    """`S_n(β)` for `n = 1…max_size` by the size stratum recursion over sizes (II.24), numbers only."""
    g = priced.grammar
    P = priced.probabilities.array ** beta
    S = np.zeros((len(g.rules), max_size + 1))
    refs = [[g.rule_positions[r] for r in p.refs] for p in g.productions]
    # partial[k][j][t]: the size-t coefficient of the product of the first j+1 children's series
    partial = [np.zeros((len(r), max_size + 1)) for r in refs]
    for n in range(1, max_size + 1):
        t = n - 1  # every child-size total t < n is final once the sizes below n are
        for k, children in enumerate(refs):
            for j, child in enumerate(children):
                if j == 0:
                    partial[k][0, t] = S[child, t]
                else:
                    partial[k][j, t] = partial[k][j - 1, : t + 1] @ S[child, t::-1]
        for k, children in enumerate(refs):
            r = g.prod_rule[k]
            if not children:
                S[r, n] += P[k] if n == 1 else 0.0
            else:
                S[r, n] += P[k] * partial[k][-1, t]
    start = g.start_index if rule is None else g.rule_index(rule)
    return S[start]


@cache
def light_law(make, charge_kind="step"):
    """`(priced, law, tail)` for a battery grammar at its light shares, enumerated as far as
    `max_count = 60000` derivations allow; `tail` is the mass the list leaves out."""
    import scfg

    g = make()
    charge = scfg.UnitCharge() if charge_kind == "unit" else None
    priced = g.price(charge=charge, shares=light_shares(g))
    for size in (16, 14, 12, 10, 9, 8):
        try:
            law = enumerate_law(priced, max_size=size, max_count=60_000)
        except RuntimeError:
            continue
        return priced, law, max(0.0, 1.0 - sum(pr for _, pr in law))
    raise RuntimeError(f"{make.__name__}: no enumeration fits")


HARD = 'A -> A A B | "x"\nB -> B B B B | A | "y" [cost=9]'  # a grammar whose powered systems overflow a double


def wild_shares(g, rng, spread=3.0):
    """Shares spread over `e^{±spread}` (log-normal), rows summing to `n_R`."""
    m = np.exp(rng.normal(0, spread, len(g.productions)))
    return m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
