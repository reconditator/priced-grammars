"""The fringe decomposition (II.4): the expected total of a subtree statistic over the nodes of one rule.

For nonnegative `χ_S` on `Der(S)`, with `χ̄(S) := 𝔼[χ_S]` under the pricing output from `S`,

    𝔼[ Σ_{u ∈ τ_s, R_u = S} χ_S((τ_s)_u) ] = v_s(S) χ̄(S)      in [0, ∞],

the subtree hanging from each `S`-node of a derivation from `s` having the law of a derivation from `S` (II.4,
Lean `PricedGrammars.Book.ChapterII.lintegral_derivFringeTotal_eq_expectedVisits_mul`): one linear solve for the visits `v_s` (II.2) and one for each mean the module computes. The node
set must be chosen by ANCESTRY: summing only over the `S`-nodes whose own subtree has a property is the
statistic `χ_S · [property]`, whose mean is not `χ̄(S)` times the chance of the property (witness W-II.4, Lean
`PricedGrammars.Book.ChapterII.witness_stayGrammar_fringeAncestry`: on `S → a⟨S⟩ | ε` at shares `(3/2, 1/2)`, over the nodes whose subtree has at least two
applications the expected total size is `3`, not the expected count `1` times the expected size `2`).

## Implements
II.4 (the fringe decomposition, `fringe`; Lean `PricedGrammars.Book.ChapterII.lintegral_derivFringeTotal_eq_expectedVisits_mul`, `PricedGrammars.Book.ChapterII.witness_stayGrammar_fringeAncestry`) at every priced grammar and every
cut pricing's cut law (its rows on the full skeleton). The visits are `visitation.visits` (II.2).

## Scope
The statistic is given by its means: a mapping `{rule: χ̄}` (the caller computed `𝔼[χ_S]`, infinite values
allowed), or one of the built-in tree statistics whose means are linear solves — `"one"` (`χ ≡ 1`: the fringe
total is the visits), `"size"` (the node count of the subtree), `"charge"` (the accumulated charge of the
subtree, `Γ_γ`, at the pricing's own charge). Floating point, not enclosed.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..errors import InvalidArgument, WrongType
from ..grammar import NamedArray
from . import common
from .visitation import visits as _visits

STATISTICS = ("one", "size", "charge")


@dataclass(frozen=True, eq=False)
class Fringe:
    """The fringe decomposition at one start (`fringe`; II.4).

    `visits` is `v_s(S)`; `means` is `χ̄(S) = 𝔼[χ_S]`; `per_rule` is `v_s(S) χ̄(S)` (`0 · ∞ = 0`: a rule never
    visited contributes nothing), the expected total of `χ_S` over the `S`-nodes of a derivation from `start`;
    `total` the sum of `per_rule` over `rules` (every rule when none were named), in `[0, ∞]`.
    """

    start: str
    visits: NamedArray
    means: NamedArray
    per_rule: NamedArray
    rules: tuple[str, ...]
    total: float


def _means(priced: Any, statistic: Any) -> np.ndarray:
    g = priced.grammar
    n = len(g.rules)
    if isinstance(statistic, str):
        if statistic not in STATISTICS:
            raise InvalidArgument(f"fringe: a built-in statistic is one of {STATISTICS}, got {statistic!r}")
        if statistic == "one":
            return np.ones(n)
        source = np.ones(n) if statistic == "size" else common.row_mean(priced, priced.charge.array)
        return common.solved(priced, source)
    if isinstance(statistic, Mapping):
        unknown = [r for r in statistic if r not in g.rules]
        if unknown:
            raise InvalidArgument(f"fringe: no rule {unknown[0]!r} in the grammar")
        values = np.zeros(n)
        for r, v in statistic.items():
            v = common.number(v, f"fringe: the mean at {r!r}")
            if v < 0:
                raise InvalidArgument(f"fringe: the mean of a nonnegative statistic is in [0, ∞], got {v!r} at {r!r}")
            values[g.rule_index(r)] = v
        return values
    raise WrongType(f"fringe: the statistic is a mapping {{rule: mean}} or one of {STATISTICS}, got {statistic!r}")


def fringe(priced: Any, statistic: Any = "size", start: str | None = None, rules: Any = None) -> Fringe:
    """The fringe decomposition `𝔼[Σ_{u∈τ_s, R_u=S} χ_S((τ_s)_u)] = v_s(S) χ̄(S)` (II.4), per rule `S` and
    summed over `rules`.

    `statistic`: the means `χ̄(S) = 𝔼[χ_S]` of a nonnegative statistic on the derivations from each rule, as a
    mapping `{rule: χ̄}` (a rule not named has mean `0`; `inf` allowed), or `"one"` (`χ ≡ 1`), `"size"` (the
    subtree's node count, `χ̄ = 𝔼|τ_S|`) or `"charge"` (its accumulated charge at the pricing's charge). `rules`:
    the rules `S` whose nodes are summed over, a set: a rule named twice counts once (every rule when None). The node set is chosen by the rule a node
    holds (ancestry), never by a property of the subtree below it — that property belongs in `χ` (witness
    W-II.4, `PricedGrammars.Book.ChapterII.witness_stayGrammar_fringeAncestry`). One linear solve for `v_s`; a measurement, nothing installed.
    """
    g = priced.grammar
    s = common.start_index(g, start)
    v = np.asarray(_visits(priced, g.rules[s]).array, dtype=float)
    chi = _means(priced, statistic)
    per = common.visited(priced, s, chi)
    if rules is None:
        names = tuple(g.rules)
    else:
        if not isinstance(rules, Iterable):
            raise WrongType(f"fringe: rules is a rule name or several, or None for every rule, got {rules!r}")
        names = (rules,) if isinstance(rules, str) else tuple(dict.fromkeys(rules))
        for r in names:
            g.rule_index(r)  # an unknown rule is refused by the grammar
    total = float(sum(per[g.rule_index(r)] for r in names))
    return Fringe(g.rules[s], g.rule_map(v), g.rule_map(chi), g.rule_map(per), names, total)
