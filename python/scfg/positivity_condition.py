"""Registration of a charge family: the positivity condition and the contract's clauses, checked numerically.

`check_family` checks, on the grammars given, the positivity condition (a positive charge on every production, I.8(b)) and
the three clauses of the contract a family proves at registration (I.D4, I.8(b)):
LOCALITY (the charge on a component reads only the sub-skeleton reachable from it: a grammar extended
by a new start above and an unrelated sibling component must charge every original production as the
original does), NAMING invariance (a renamed copy: rules renamed, each rule's productions reversed) and
MERGE invariance (a rule of a cycle split into two copies). Each extended, renamed or split grammar must
match the charge on the original, production by production. The book proves naming invariance from
locality (I.D4); it is checked here as well, since a family that fails it fails locality.

## Implements
I.8(b), I.D4 (locality, naming and merge invariance, the clauses of the contract), I.8(c) (a component
family assembled at its frozen share vector, `ComponentCharge.frozen_shares`; equal shares by default),
I.8(d) (two skeletons agreeing on the sub-skeleton reachable from a component carry the same charge on
it: the locality check is one instance).

## Scope
Positivity and the clauses are verified by evaluation on the grammars given, not proved. Locality is
tested on one extension per grammar (a new start above the old one and a cyclic sibling component no
old rule reaches), not on every pair of skeletons agreeing below a component. A merge is tested only
where the grammar has a rule other than the start on a cycle whose split keeps the components in
bijection.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from typing import Any

import numpy as np

from .charge import ChargeFamily
from .errors import InvalidArgument, ScfgError, WrongType
from .grammar import Grammar, Production, Ref

INVARIANCE_RTOL = 1e-9  # how far two equal charges may read apart, relative
LOG_RTOL = 1e-12  # and relative to their logarithm: a component's rounding grows with it down the grammar


@dataclass(frozen=True)
class PositivityConditionReport:
    """What `check_family` found.

    `least_charge` per grammar (NaN where the family failed), and `log_least_charge` its logarithm, which
    keeps its digits where the least charge lies below the smallest double and shows as 0; `failures`, one
    sentence each, prefixed by the clause that failed (`positivity condition`, `locality`, `naming`, `merge`);
    `merges_tested`, how many grammars had a merge to test; `localities_tested`, how many had their extension
    charged and compared (an extension the family fails on is a locality failure, and is not counted).
    """

    least_charge: tuple[float, ...]
    failures: tuple[str, ...]
    merges_tested: int = 0
    localities_tested: int = 0
    log_least_charge: tuple[float, ...] = ()

    @property
    def ok(self) -> bool:
        """Whether nothing failed."""
        return not self.failures


def check_family(family: ChargeFamily, grammars: Grammar | Iterable[Grammar]) -> PositivityConditionReport:
    """Check a family's contract numerically on `grammars`, one grammar or several (I.8(b), I.D4). An error the
    family raises, of whatever type, is a failure in the report: the check itself does not raise on a family.
    With no grammar at all nothing would be checked, and it is refused.

    - Positivity condition: the charge is positive and finite on every production. A data family is evaluated on
      each grammar; a component family is assembled bottom-up at its frozen share vector (`frozen_shares`; equal shares by
      default; I.8(c)).
    - Locality: the grammar extended by a new start above its start and a cyclic sibling component
      that no original rule reaches (`_extended`) agrees with the original on the sub-skeleton
      reachable from every original component (I.8(d)), so every original production must be charged
      as in the original.
    - Naming invariance: the charge on a renamed copy (rules renamed and reordered, each rule's
      productions reversed) equals the charge on the original, production by production.
    - Merge invariance: where a rule other than the start lies on a cycle, it is split into two
      copies sharing its incoming references (a merge onto the original that fuses no components); every
      production of the split grammar is charged as its image.
    For a `DataCharge` the three clauses hold by construction and the checks confirm it.
    """
    grammars = [grammars] if isinstance(grammars, Grammar) else list(grammars)
    if not grammars:
        raise InvalidArgument("check_family: no grammar was given, so nothing would be checked: pass one or more")
    for g in grammars:
        if not isinstance(g, Grammar):
            raise WrongType(f"check_family checks a family on grammars, not on {type(g).__name__}")
    log_least: list[float] = []
    failures: list[str] = []
    merges = localities = 0
    for g in grammars:
        try:
            logs = _log_charge_on(family, g)
        except Exception as err:
            log_least.append(float("nan"))
            failures.append(f"positivity condition: {g!r}: {_said(err)}")
            continue
        log_least.append(float(logs.min()))
        try:
            found = _locality_failures(family, g, logs)
            localities += 1
        except Exception as err:
            found = [f"locality: {g!r}: the grammar with a new start above fails: {_said(err)}"]
        failures += found
        failures += _naming_failures(family, g, logs)
        merge = _merge_of(g)
        if merge is not None:
            merges += 1
            failures += _merge_failures(family, g, logs, *merge)
    return PositivityConditionReport(tuple(float(np.exp(v)) for v in log_least), tuple(failures), merges, localities,
                                     tuple(log_least))


def _log_charge_on(family: ChargeFamily, g: Grammar) -> np.ndarray:
    """The logarithms of the family's charge on `g` (assembled at its frozen share vector for a component family,
    equal shares by default), validated."""
    return family.resolve(g).absolute_logs


def _said(err: Exception) -> str:
    """What a failed charge says: the package's own refusal as it stands, any other error with its type (the
    code of a caller's family can raise anything, and a bare `division by zero` names no cause)."""
    return str(err) if isinstance(err, ScfgError) else f"the family raised {type(err).__name__}: {err}"


def _compare(clause: str, g: Grammar, logs: np.ndarray, copy: np.ndarray, what: str) -> list[str]:
    """Failures where the charge on `g` differs from the copy's charge, both given by their logarithms (a
    component's charge can lie below the smallest double, where every float view shows the same 0)."""
    tolerance = INVARIANCE_RTOL + LOG_RTOL * np.abs(logs)
    bad = np.flatnonzero(~(np.abs(logs - copy) <= tolerance))
    return [
        f"{clause}: {g!r}: production {g.productions[k].key} is charged {_shown(logs[k])}, "
        f"its {what} {_shown(copy[k])}"
        for k in bad[:3]
    ]


def _shown(log_charge: float) -> str:
    """A charge given by its logarithm, as a number where a double holds it."""
    return f"{math.exp(log_charge):.12g}" if abs(log_charge) < 700 else f"e^({log_charge:.12g})"


def _locality_failures(family: ChargeFamily, g: Grammar, logs: np.ndarray) -> list[str]:
    """Charge `_extended(g)` and compare it, read back onto `g`'s productions. What the family raises on the
    extension is raised: the caller reports it, and counts only the extensions charged."""
    copy = _extended(g)
    extended = _log_charge_on(family, copy)
    image_of = np.array([copy.production_positions[p.key] for p in g.productions])
    return _compare("locality", g, logs, extended[image_of], "charge in the grammar with a new start above")


def _extended(g: Grammar) -> Grammar:
    """`g` with a new start above its start and an unrelated cyclic sibling component (I.8(d)).

    The new start `T` has `T → ⟨s⟩⟨Z⟩ | ⟨Z⟩ | "t"` and the sibling `Z → ⟨Z⟩⟨Z⟩ | "z" | "z′"` (branching,
    two exits); no rule of `g` reaches `T` or `Z`, so the sub-skeleton reachable from every component
    of `g` is the same in both grammars, and a local family charges every production of `g` alike.
    """
    top, sib = "_top", "_sib"
    while top in g.rule_positions or sib in g.rule_positions:
        top, sib = top + "_", sib + "_"
    rules: dict[str, list[Any]] = {top: [[Ref(g.start), Ref(sib)], [Ref(sib)], ["t"]],
                                   sib: [[Ref(sib), Ref(sib)], ["z"], ["z′"]]}
    for r in g.rules:
        rules[r] = [_relabelled(p, lambda name: name) for p in g.rule(r)]
    return Grammar(rules, start=top)


def _naming_failures(family: ChargeFamily, g: Grammar, logs: np.ndarray) -> list[str]:
    """Charge a renamed copy of `g` and read it back onto `g`'s productions."""
    copy, image_of = _renamed(g)
    try:
        renamed = _log_charge_on(family, copy)
    except Exception as err:
        return [f"naming: {g!r}: the renamed copy fails: {_said(err)}"]
    return _compare("naming", g, logs, renamed[image_of], "image in the renamed copy")


def _renamed(g: Grammar) -> tuple[Grammar, np.ndarray]:
    """An isomorphic copy: rules renamed `_r<k>` in reverse order, each rule's productions reversed.

    Returns the copy and, for each production of `g`, the position of its image in the copy.
    """
    name = {r: f"_r{k}" for k, r in enumerate(g.rules)}
    rules = {}
    for r in reversed(g.rules):
        rules[name[r]] = [_relabelled(p, lambda s: name[s]) for p in reversed(g.rule(r))]
    copy = Grammar(rules, start=name[g.start])
    image_of = [
        copy.production_positions[(name[p.rule], len(g.rule(p.rule)) - 1 - p.index)]
        for p in g.productions
    ]
    return copy, np.array(image_of)


def _relabelled(p: Production, rename: Callable[[str], str]) -> tuple[list[Any], dict[str, Any]]:
    """A production with `p`'s content and its references renamed one by one."""
    body = [Ref(rename(s.name)) if isinstance(s, Ref) else s for s in p.body]
    return body, {"cost": p.cost, "label": p.label}


def _merge_failures(
    family: ChargeFamily, g: Grammar, logs: np.ndarray, split: Grammar, image_of: np.ndarray
) -> list[str]:
    try:
        split_logs = _log_charge_on(family, split)
    except Exception as err:
        return [f"merge: {g!r}: the split copy fails: {_said(err)}"]
    return _compare("merge", split, split_logs, logs[image_of], "image in the original")


def _merge_of(g: Grammar) -> tuple[Grammar, np.ndarray] | None:
    """A grammar that merges onto `g` fusing no components (I.D4), with its production images.

    A rule `R` other than the start, on a cycle, is split into `R` and a copy `R'` with the same
    productions; the references to `R` alternate between the two. The split is kept when both
    copies are reached and the components stay in bijection. Returns None when no rule qualifies.
    """
    for comp in g.condensation:
        if not comp.cyclic:
            continue
        for k in comp.rules:
            if g.rules[k] != g.start:
                found = _split(g, g.rules[k])
                if found is not None:
                    return found
    return None


def _split(g: Grammar, rule: str) -> tuple[Grammar, np.ndarray] | None:
    twin = rule + "'"
    while twin in g.rule_positions:
        twin += "'"
    seen = iter(range(10**9))

    def target(name: str) -> str:
        return name if name != rule else (rule if next(seen) % 2 == 0 else twin)

    rules: dict[str, list[Any]] = {}
    origin: list[int] = []
    for r in g.rules:
        for owner in (r, twin) if r == rule else (r,):
            rules[owner] = []
            for p in g.rule(r):
                rules[owner].append(_relabelled(p, target))
                origin.append(g.production_positions[p.key])
    split = Grammar(rules, start=g.start)
    if split.pruned or len(split.condensation) != len(g.condensation):
        return None
    if split.component(rule) != split.component(twin):
        return None
    return split, np.array(origin)  # nothing pruned: the order of construction
