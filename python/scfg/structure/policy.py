"""The share policies of a structure change (VII.D20, G78): which share vector the change hands on.

`Keep` (the default: the change's keep rule, each altered row rescaled), `Law` (the old law carried
along the change, read through the chart in logs; refused where the change offers none — for FORGET,
where its sufficient test fails, though a vector may still exist: VII.D20's LAW is a sufficient test),
`Equal`, and `Given` (a caller's share vector on the new skeleton, checked). `share_policy` reads the
`shares=` argument of every change: a policy, None (`Keep()`), or a share vector (`Given(...)`).
Every policy yields a share vector; the shared act that applies it is in `change.py`.

## Implements
VII.D20 (KEEP, LAW, EQUAL, GIVEN), VII.35 / G78 (every policy a share vector); the policies are the
Lean's share rules (`PricedGrammars.Skeleton.ShareRules`) handed on by
`PricedGrammars.Skeleton.handOn`, safe at every recorded change
(`PricedGrammars.Skeleton.RecordedChange.offer_safe`, VII.42(a)).

## Scope
A policy reads the change only through `keep`, `carried_log_law` (or `carried_log_law_at(old, skeleton,
charge)` where the carried law reads the charge in force on the new skeleton: the union's start row),
`no_law` and `describe`.
"""

from __future__ import annotations

import abc
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

import numpy as np

from .. import chart
from .._frozen import set_frozen
from ..charge import Resolved
from ..errors import GrammarError, Refused, WrongType
from ..grammar import Grammar
from ..maps import refuse_nan
from ..priced import PricedGrammar, log_read_off, priced_of
from ..systems import log_row_sum

if TYPE_CHECKING:
    from .change import Skeleton, StructureChange


class SharePolicy(abc.ABC):
    """Which share vector a change hands on (VII.D20, G78); every policy yields a share vector."""

    @abc.abstractmethod
    def shares(
        self, change: "StructureChange", old: PricedGrammar, skeleton: Skeleton, charge: Resolved
    ) -> np.ndarray:
        """The share vector on `skeleton.grammar`, rows summing to the production counts; `charge` is the charge in
        force there."""


@dataclass(frozen=True)
class Keep(SharePolicy):
    """KEEP: the old shares carried by the change's keep rule, each altered row rescaled (the default)."""

    def shares(self, change, old, skeleton, charge):
        log_m = change.log_keep(old, skeleton)
        if log_m is not None:
            return rescaled_log_rows(skeleton.grammar, log_m)
        return rescaled_rows(skeleton.grammar, change.keep(old, skeleton))


@dataclass(frozen=True)
class Law(SharePolicy):
    """LAW: the share vector at which the new pricing is the old law carried along the change (I.21).

    Refused (with the reason) where the change offers none (VII.35(c), VII.D20): for most changes because
    no law-keeping vector exists (a lift adds derivations the old law gives probability zero); for FORGET
    where its sufficient test fails (VII.D20's LAW is a sufficient test; a vector may still exist).
    """

    def shares(self, change, old, skeleton, charge):
        at = getattr(change, "carried_log_law_at", None)  # a law that reads the charge in force (a union)
        log_Q = at(old, skeleton, charge) if at is not None else change.carried_log_law(old, skeleton)
        if log_Q is None:
            raise Refused(f"{change.describe()}: no law-keeping share vector ({change.no_law})")
        if not np.all(np.isfinite(log_Q)):  # positive in exact arithmetic; −inf only past the floats' range
            raise Refused(f"{change.describe()}: a probability of the carried law is not a positive number "
                          "even in logarithms (the law is too concentrated for double precision)")
        # read in logs, so a probability below 1e-308 keeps its share; a cut pricing hands on a cut
        # pricing: the chart of the new cut skeleton at its frozen charge (I.22)
        g = skeleton.grammar
        log_m = log_read_off(g, log_Q, charge)
        return rescaled_log_rows(g, log_m)


@dataclass(frozen=True)
class Equal(SharePolicy):
    """EQUAL: equal shares on the new skeleton, always available."""

    def shares(self, change, old, skeleton, charge):
        return np.ones(len(skeleton.grammar.productions))


@dataclass(frozen=True, eq=False)
class Given(SharePolicy):
    """GIVEN: a share vector on the new skeleton, from the caller; checked, refused if it is not one.

    `shares` is anything `Grammar.price` accepts (`{rule: [...]}`, `{(rule, i): m}`, an array over the
    new productions), or a function of the new grammar returning one.
    """

    shares_spec: Any

    def __post_init__(self) -> None:
        if not callable(self.shares_spec):
            refuse_nan(self.shares_spec, "shares")
        set_frozen(self, shares_spec=_copied(self.shares_spec))

    def shares(self, change, old, skeleton, charge):
        spec = self.shares_spec
        if callable(spec):
            spec = spec(skeleton.grammar)
        try:
            return chart.shares_array(skeleton.grammar, spec)
        except GrammarError as err:
            raise Refused(f"{change.describe()}: the given shares are not a share vector: {err}") from err


def rescaled_rows(grammar: Grammar, m: np.ndarray) -> np.ndarray:
    """Each row multiplied by one factor so that it sums to its production count (VII.D20)."""
    m = np.asarray(m, dtype=float)
    r = grammar.prod_rule
    sums = np.bincount(r, m, minlength=len(grammar.rules))
    return m * grammar.n[r] / sums[r]


def rescaled_log_rows(grammar: Grammar, log_m: np.ndarray) -> Any:
    """`rescaled_rows` in logarithms: a share below the smallest double keeps its place in its row."""
    totals = log_row_sum(log_m, grammar.prod_rule, len(grammar.rules))
    return grammar.log_production_map(log_m - (totals - np.log(grammar.n))[grammar.prod_rule])


def _copied(spec: Any) -> Any:
    """The caller's share vector with its arrays, dicts and lists copied: a later change to them does not reach it."""
    if isinstance(spec, np.ndarray):
        return spec.copy()
    if isinstance(spec, dict):
        return {k: _copied(v) for k, v in spec.items()}
    if isinstance(spec, list):
        return [_copied(v) for v in spec]
    return spec


def share_policy(shares: Any) -> "SharePolicy":
    """The `shares=` argument of a change read as a policy: a `SharePolicy` as given (`Keep()`, `Law()`,
    `Equal()`, `Given(...)`); None is `Keep()`; anything else is a share vector on the new skeleton
    (`{rule: [...]}`, `{(rule, i): m}`, an array, or a function of the new grammar), read as
    `Given(shares)`."""
    if isinstance(shares, SharePolicy):
        return shares
    if shares is None:
        return Keep()
    if isinstance(shares, type) and issubclass(shares, SharePolicy):
        raise WrongType(f"shares={shares.__name__} is the class; pass an instance: shares={shares.__name__}()")
    if isinstance(shares, str):
        raise WrongType(f"shares={shares!r} names no policy; pass Keep(), Law(), Equal() or a share vector on the new "
                        "skeleton (from scfg.structure)")
    return Given(shares)


def pricing(value: Any, what: str) -> PricedGrammar:
    """The pricing `value` stands for: a `PricedGrammar`, or the `.priced` of a record carrying one (a `Change`, an
    `Estimate`, ...); anything else is `WrongType`, saying what to pass to `what`."""
    priced = priced_of(value)
    if not isinstance(priced, PricedGrammar):
        raise WrongType(f"{what} takes a priced grammar (a Grammar: call .price() first), got {type(priced).__name__}")
    return priced
