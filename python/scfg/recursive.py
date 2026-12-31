"""Recursive programs at finitely many vertices (IX.D37): a program's three skeletons, the pricing of a share
profile on one of them, and the readings of the program's own rows.

A recursive program (IX.D37) is a set of routines; each vertex lies in one routine and is of one of three kinds: an
ORDINARY vertex with a row `tr(v, ·)` over the vertices of its routine (read, never installed, never
rescaled), an OUTLET of its routine, or a CALL vertex naming an INLET `il(c)` of some routine and, for every outlet `x`
of that routine, a RETURN VERTEX `rv(c, x)` of its own routine. Community (nearest names, IX.D37): the
recursive Markov chain of Etessami and Yannakakis (2009), whose component, entry, exit, box with its call port, and
return port are here a routine, an inlet, an outlet, a call vertex, and a return vertex.

- The three skeletons, each an admissible `Grammar` from a start or a refusal naming the rule that is not productive:
  `vertex_skeleton` (IX.D38: a call references its inlet and the return vertex of one chosen outlet),
  `skeleton_at_every_outlet` (IX.D49: a call references its inlet and the return vertex of every outlet returnable
  from it, `returnable_outlets`), `outcome_skeleton` (IX.D39: the pairs of a vertex and an outcome, with the
  outcome table's values beside it).
- `price`: a share profile and a charge priced by the package's solver (`Grammar.price`) on either skeleton, and what
  IX.141 and IX.143(a)–(d) state of the pricing output there. The vertex skeleton is the default where every routine
  has at most one outlet (the two skeletons are then one, IX.143(a)), the skeleton at every outlet otherwise: on the
  vertex skeleton the program with the priced rows need not return (IX.143(e), IX.W95: from `a` it returns with
  probability `37/163`). `profile_of` reads, through the chart, the profile that prices the program's own rows, and
  refuses where none does (IX.23(c) on the vertex skeleton, IX.143(c) on the skeleton at every outlet); a program that
  returns but whose rows no profile there prices is reported so, never repaired (IX.143(f), IX.W96). Where the floats
  cannot place the rows' law against finite expected charge, the refusal says "not placed" and claims nothing of
  whether a profile exists.
- The readings of the program's own rows, where every routine has at most one outlet: `returning` (the returning
  probability, IX.127(a), and IX.127(b)'s criterion evaluated through `phases.phase` on the rows), `reward`
  (IX.127(c)), `conditioned_on_returning` (IX.127(d)). At any number of outlets: `returning`, `outcome_probabilities`
  (IX.128(a)) and `conditioned_on_outlet` (IX.128(b), (d)). With several outlets, whether the program returns with
  probability one is settled by a table checked in exact arithmetic (IX.273(b), (d); `returning`); the line of a run
  that never returns (IX.129) is not offered here.
- A verdict is proved or it is not given: where the floats cannot place a radius against one it is settled in exact
  arithmetic on the rows as they were given, and where the program is too large for that
  `returns_with_probability_one` is None and no expected reward is given as a value, the reason "within the floats'
  tolerance of the edge: not settled".

A program on countably many vertices is read through `scfg.countable` on its vertex skeleton (IX.127(b): the
criterion of returning does not carry there).

## Implements
IX.D37, IX.D38, IX.D39, IX.D49 (the objects); IX.141, IX.143(a), (b), (d) (`price`), IX.23(c), IX.143(c)
(`profile_of`), IX.143(e), (f) (the default skeleton, the refusal of `profile_of`); IX.127(a)–(d)
(`returning`, `reward`, `conditioned_on_returning`); IX.128(a), (b), (d) (`outcome_probabilities`,
`conditioned_on_outlet`); IX.273(b), (d2) (`returning` at several outlets).

## Scope
Finitely many vertices. Rows given exactly (`int`, `fractions.Fraction`) are checked to sum to one exactly; a row
with a `float` within `ROW_TOLERANCE`. Floating point for every solve, by the package's solvers (`Grammar.price`,
`phases.phase`, `named.log_tree_total`, `linear`), with their certificates and their `Undecided` where the floats
cannot place a radius against one.
"""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from types import MappingProxyType
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

from . import finishing, linear, named, phases
from .certify import U
from .countable import reference_counts
from .errors import InvalidArgument, NotProductive, Refused, Undecided, UnknownName, WrongType
from .grammar import Grammar, Ref
from .graph import productivity

NR = "nr"  # the outcome "no return" (IX.D39); no vertex may carry this name
ROOT = "every outcome"  # the start of the outcome table's one system, a name no pair "(v, o)" has
ROW_TOLERANCE = 1e-9  # a row with a float sums to one within this; an exact row sums to one exactly
VERTEX, EVERY_OUTLET = "vertex skeleton", "skeleton at every outlet"
INFLATIONS = (1e-13, 1e-11, 1e-9, 1e-7)  # how far a computed table is raised before it is checked to be a supersolution
DENOMINATOR = 10**6  # the rational values tried for a return table solved by a simple program's equations
NOT_SETTLED = "within the floats' tolerance of the edge: not settled"  # the reason where no verdict is issued


@dataclass(frozen=True)
class Call:
    """A call vertex: its inlet and, for every outlet of the inlet's routine, the return vertex (IX.D37)."""

    inlet: str
    returns: Mapping[str, str]


class _Outlet:
    def __repr__(self) -> str:
        return "OUTLET"


OUTLET = _Outlet()  # the description of an outlet


def _number(value: Any, what: str) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction, float, np.integer, np.floating)):
        raise WrongType(f"{what} is a number (int, fractions.Fraction or float), got {value!r}")
    try:
        finite = math.isfinite(float(value))
    except OverflowError:
        raise InvalidArgument(f"{what} is past the largest double, and the program is solved in doubles") from None
    if not finite or value < 0:
        raise InvalidArgument(f"{what} is finite and nonnegative, got {value!r}")
    if isinstance(value, (float, np.floating)):
        return Fraction(float(value))
    # Python's own integer: a Fraction built on a NumPy one keeps its 64 bits and overflows in silence
    return Fraction(int(value) if isinstance(value, np.integer) else value)


def _one(row: Mapping, what: str) -> dict:
    """A row read as given: nonnegative numbers summing to one (exactly, or within ROW_TOLERANCE with a float)."""
    if not isinstance(row, Mapping):
        raise WrongType(f"{what} maps each vertex it steps to to a number (a mapping), got {row!r}")
    vals = {k: _number(v, f"{what} at {k!r}") for k, v in row.items()}
    exact = all(not isinstance(v, (float, np.floating)) for v in row.values())
    total = sum(vals.values(), Fraction(0))
    if (total != 1) if exact else abs(total - 1) > ROW_TOLERANCE:
        raise InvalidArgument(f"{what} sums to {float(total)!r}, not one (a row is read as given, never rescaled)")
    return {k: v for k, v in vals.items() if v > 0}


def _pair(v: str, o: str) -> str:
    return f"({v}, {o})"


class RecursiveChain:
    """A recursive program at finitely many vertices (IX.D37), validated and held read only.

    `RecursiveChain(routines, start=None)`: `routines` maps a routine's name to its vertices, each described as an
    ordinary vertex's row (a mapping from the vertices of its routine to probabilities summing to one), `OUTLET`, or
    `Call(inlet, returns)` (`returns` maps every outlet of the inlet's routine to a vertex of the caller's routine).
    `start` (default: the first vertex given) is where the skeletons and readings start when no vertex is named. The
    description is copied: a later change to the caller's mappings changes nothing here. A zero in a
    row is not a step (IX.D38)."""

    def __init__(self, routines: Mapping[str, Mapping[str, Any]], start: str | None = None):
        self.routine_of, self.kind, self.rows, self.inlet, self.returns = {}, {}, {}, {}, {}
        outlets: dict[str, list[str]] = {}
        if not isinstance(routines, Mapping):
            raise WrongType(f"routines maps a routine's name to its vertices (a mapping), got {routines!r}")
        for r, vertices in routines.items():
            if not isinstance(r, str) or not isinstance(vertices, Mapping):
                raise WrongType(f"routines maps a routine's name (str) to its vertices (a mapping), got {r!r}")
            outlets[r] = []
            for v, spec in vertices.items():
                if not isinstance(v, str) or not v or v == NR or v in self.routine_of:
                    raise InvalidArgument(f"vertex {v!r}: a vertex is a nonempty str other than {NR!r}, in one routine")
                self.routine_of[v] = r
                if spec is OUTLET:
                    self.kind[v] = "outlet"
                    outlets[r].append(v)
                elif isinstance(spec, Call):
                    if not isinstance(spec.returns, Mapping) or not all(
                            isinstance(u, str) for u in (spec.inlet, *spec.returns, *spec.returns.values())):
                        raise WrongType(f"call {v!r} is Call(inlet, returns), the inlet a vertex (str) and returns a "
                                        f"mapping from the outlets of its routine to vertices, got {spec!r}")
                    self.kind[v], self.inlet[v], self.returns[v] = "call", spec.inlet, dict(spec.returns)
                elif isinstance(spec, Mapping):
                    self.kind[v], self.rows[v] = "ordinary", MappingProxyType(_one(spec, f"the row of {v!r}"))
                    if not self.rows[v]:
                        raise InvalidArgument(f"the row of {v!r} has no step")
                else:
                    raise WrongType(f"vertex {v!r}: a row (mapping), OUTLET or Call(inlet, returns), got {spec!r}")
        self.outlets = MappingProxyType({r: tuple(xs) for r, xs in outlets.items()})
        for v, row in self.rows.items():
            for w in row:
                if self.routine_of.get(w) != self.routine_of[v]:
                    raise InvalidArgument(f"the row of {v!r} steps to {w!r}, not a vertex of its routine")
        for c, il in self.inlet.items():
            if il not in self.routine_of:
                raise InvalidArgument(f"call {c!r}: its inlet {il!r} is not a vertex")
            want = self.outlets[self.routine_of[il]]
            if set(self.returns[c]) != set(want):
                raise InvalidArgument(f"call {c!r}: return vertices are given for {sorted(self.returns[c])}, the "
                                      f"outlets of the inlet's routine are {sorted(want)}")
            for x in want:
                if self.routine_of.get(self.returns[c][x]) != self.routine_of[c]:
                    raise InvalidArgument(f"call {c!r}: rv({c}, {x}) = {self.returns[c][x]!r} is not a vertex of "
                                          "its routine")
            self.returns[c] = tuple((x, self.returns[c][x]) for x in want)
        if not self.routine_of:
            raise InvalidArgument("a recursive program has at least one vertex")
        names = [_pair(v, o) for v in self.routine_of for o in (*self.outlets[self.routine_of[v]], NR)]
        if len(set(names)) != len(names):
            raise InvalidArgument("two pairs of a vertex and an outcome share a name: rename the vertices")
        self.start = next(iter(self.routine_of)) if start is None else start
        if not isinstance(self.start, str) or self.start not in self.routine_of:
            raise InvalidArgument(f"start {self.start!r} is not a vertex")
        for name in ("routine_of", "kind", "rows", "inlet", "returns"):
            setattr(self, name, MappingProxyType(getattr(self, name)))
        self._cache: dict = {}

    def __repr__(self) -> str:
        return (f"<RecursiveChain start={self.start!r}: {len(self.outlets)} routines, {len(self.kind)} vertices "
                f"({len(self.inlet)} calls)>")

    def _vertex(self, v: str | None) -> str:
        """`v`, a vertex of the program; the start where none is named."""
        if v is None:
            return self.start
        if not isinstance(v, str) or v not in self.kind:
            raise UnknownName(v, self.kind, "vertex")
        return v

    @property
    def at_most_one_outlet(self) -> bool:
        """Every routine has at most one outlet (IX.127, IX.143(a))."""
        return all(len(xs) <= 1 for xs in self.outlets.values())

    # -- the skeletons ---------------------------------------------------------------------------------------

    def returnable_outlets(self) -> Mapping[str, frozenset]:
        """IX.D49: the least relation, read from the steps alone, in which `x` is returnable from the outlet `x`,
        from an ordinary vertex when from one of its steps, and from a call `c` when from `rv(c, x′)` for an
        outlet `x′` returnable from `il(c)`. Every outlet returnable from `v` is an outlet of `v`'s routine."""
        rel: dict[str, set] = {v: set() for v in self.kind}
        steps_to, called_at, returned_to = defaultdict(list), defaultdict(list), defaultdict(list)
        for v, row in self.rows.items():
            for w in row:
                steps_to[w].append(v)
        for c, rvs in self.returns.items():
            called_at[self.inlet[c]].append(c)
            for x, rv in rvs:
                returned_to[rv].append((c, x))
        todo = [(v, v) for v, k in self.kind.items() if k == "outlet"]
        while todo:
            v, x = todo.pop()
            if x in rel[v]:
                continue
            rel[v].add(x)
            todo += [(u, x) for u in steps_to[v]]
            todo += [(c, x) for c, y in returned_to[v] if y in rel[self.inlet[c]]]
            for c in called_at[v]:  # `x` is now returnable from the inlet of `c`
                todo += [(c, z) for z in rel[dict(self.returns[c])[x]]]
        return MappingProxyType({v: frozenset(s) for v, s in rel.items()})

    def _refs(self, skeleton: str, chosen: Mapping | None = None) -> dict[str, list[tuple]]:
        """The productions of every vertex on a skeleton, each a tuple of referenced vertices."""
        if chosen is not None:
            if not isinstance(chosen, Mapping):
                raise WrongType(f"chosen maps a routine to one of its outlets, got {chosen!r}")
            if skeleton != VERTEX:
                raise InvalidArgument(f"chosen names the outlet taken on the vertex skeleton; on the {skeleton} every "
                                      "returnable outlet is taken and chosen has no meaning")
            for r, x in chosen.items():
                if r not in self.outlets:
                    raise InvalidArgument(f"chosen names {r!r}, which is not a routine")
                if x not in self.outlets[r]:
                    raise InvalidArgument(f"chosen outlet {x!r} is not an outlet of routine {r!r}")
        chosen = dict(chosen or {})
        ret = self.returnable_outlets() if skeleton == EVERY_OUTLET else None
        out = {}
        for v, k in self.kind.items():
            if k == "ordinary":
                out[v] = [(w,) for w in self.rows[v]]
            elif k == "outlet":
                out[v] = [()]
            else:
                il, rvs = self.inlet[v], dict(self.returns[v])
                xs = self.outlets[self.routine_of[il]]
                if ret is not None:
                    out[v] = [(il, *(rvs[x] for x in xs if x in ret[il]))]
                else:
                    x = chosen.get(self.routine_of[il], xs[0] if xs else None)
                    if x is not None and x not in xs:
                        raise InvalidArgument(f"chosen outlet {x!r} is not an outlet of routine {self.routine_of[il]!r}")
                    out[v] = [(il,) if x is None else (il, rvs[x])]
        return out

    @staticmethod
    def _grammar(refs: Mapping[str, list[tuple]], start: str, what: str) -> Grammar:
        rules = {v: [[Ref(w) for w in body] for body in bodies] for v, bodies in refs.items()}
        try:
            return Grammar(rules, start=start)
        except NotProductive as err:
            raise NotProductive(err.rules, f"the {what} from {start!r} is not productive: the rule(s) named have "
                                           "no finite derivation (admissibility, I.D1)") from err

    def vertex_skeleton(self, start: str | None = None, chosen: Mapping | None = None) -> Grammar:
        """IX.D38's vertex skeleton from `start`, as an admissible `Grammar` (rules: the vertices reached; rule
        `v`'s productions: one per step of an ordinary vertex in its row's order, one with no references at an
        outlet, `⟨il(c)⟩⟨rv(c, x)⟩` at a call, `x` the outlet `chosen` names for the inlet's routine (default: its
        first outlet), `⟨il(c)⟩` when that routine has none). Raises `NotProductive` naming the rules with no
        finite derivation."""
        return self._grammar(self._refs(VERTEX, chosen), self._vertex(start), VERTEX)

    def skeleton_at_every_outlet(self, start: str | None = None) -> Grammar:
        """IX.D49's skeleton at every outlet from `start`, as an admissible `Grammar`: the vertex skeleton's
        productions except at a call `c`, whose one production references `il(c)` and `rv(c, x)` for every outlet
        `x` returnable from `il(c)` (`returnable_outlets`; twice where two outlets share a return vertex). At
        finitely many vertices the returnable outlets are finitely many. Raises `NotProductive` as above."""
        return self._grammar(self._refs(EVERY_OUTLET), self._vertex(start), EVERY_OUTLET)

    def _outcome_refs(self) -> dict[tuple, list[tuple]]:
        """IX.D39's outcome table: pair -> [(referenced pairs, value)], the values read from the rows."""
        out: dict[tuple, list[tuple]] = {}
        for v, k in self.kind.items():
            for o in (*self.outlets[self.routine_of[v]], NR):
                if k == "ordinary":
                    out[v, o] = [(((w, o),), p) for w, p in self.rows[v].items()]
                elif k == "outlet":
                    out[v, o] = [((), Fraction(int(o == v)))]
                else:
                    il, rvs = self.inlet[v], self.returns[v]
                    out[v, o] = ([(((il, NR),), Fraction(1))] if o == NR else []) + \
                        [(((il, x), (rv, o)), Fraction(1)) for x, rv in rvs]
                    if not out[v, o]:
                        out[v, o] = [((), Fraction(0))]
        return out

    def outcome_skeleton(self, start: tuple | None = None) -> OutcomeSkeleton:
        """IX.D39's outcome skeleton from the pair `start` (default `(start vertex, NR)`) as an admissible
        `Grammar`, rule `"(v, o)"` for the pair `(v, o)`, with the outcome table's value at each production (read,
        never installed; a row at a call `c` sums to the number of outlets of the called routine at an outlet
        outcome, and to one more at `(c, nr)`, whose productions are `⟨(il(c), nr)⟩` and one per outlet `x′`,
        each at one, IX.D39). Raises
        `NotProductive` naming the pairs with no finite derivation."""
        table = self._outcome_refs()
        s = (self.start, NR) if start is None else start
        if not (isinstance(s, (tuple, list)) and len(s) == 2 and all(isinstance(u, str) for u in s)):
            raise WrongType(f"start is a pair (vertex, outcome), the outcome an outlet of its routine or {NR!r}; got {s!r}")
        s = (self._vertex(s[0]), s[1])
        if s not in table:
            raise InvalidArgument(f"{s!r} is not a pair of a vertex and one of its outcomes, which are "
                                  f"{[*self.outlets[self.routine_of[s[0]]], NR]}")
        rules = {_pair(*R): [[Ref(_pair(*S)) for S in refs] for refs, _ in prods] for R, prods in table.items()}
        try:
            g = Grammar(rules, start=_pair(*s))
        except NotProductive as err:
            raise NotProductive(err.rules, "the outcome skeleton is not productive there (I.D1)") from err
        pairs = {_pair(*R): R for R in table}
        values = {(r, i): table[pairs[r]][i][1] for r in g.rules for i in range(g.n[g.rule_index(r)])}
        return OutcomeSkeleton(g, MappingProxyType(values), MappingProxyType({r: pairs[r] for r in g.rules}))

    # -- pricing -----------------------------------------------------------------------------------------------

    def _known_keys(self, spec: Any, what: str) -> None:
        """Refuse a key of the mapping `spec` that is neither a vertex nor a step of the program."""
        for key in spec if isinstance(spec, Mapping) else ():
            step = isinstance(key, tuple) and len(key) == 2 and key[1] in self.rows.get(key[0], ())
            if not step and key not in self.kind:
                raise UnknownName(key, self.kind, f"vertex or step (v, w), a key of {what},")

    @staticmethod
    def _value(spec: Any, v: str, w: str | None, what: str, positive: bool = False) -> float:
        """The value at vertex `v` (at its step to `w` where it is ordinary) from None (one), a number, or a
        mapping keyed by a vertex or a step `(v, w)`."""
        where = v if w is None else (v, w)
        val = 1 if spec is None else spec
        if isinstance(spec, Mapping):
            val = spec.get(where, spec.get(v))
            if val is None:
                raise InvalidArgument(f"{what}: no value at {where!r}")
        q = float(_number(val, f"{what} at {where!r}"))
        if positive and q <= 0:
            raise InvalidArgument(f"{what} is positive at every production (and not below the smallest double), got "
                                  f"{val!r} at {where!r}")
        return q

    def _values(self, spec: Any, refs: Mapping, what: str, positive: bool) -> dict[tuple, float]:
        """`(vertex, i) -> value` at every production of `refs` (`_value`)."""
        self._known_keys(spec, what)
        out = {}
        for v, bodies in refs.items():
            steps = self.rows[v] if self.kind[v] == "ordinary" else [None] * len(bodies)
            out.update({(v, i): self._value(spec, v, w, what, positive) for i, w in enumerate(steps)})
        return out

    def _shares(self, profile: Any) -> dict[tuple, float]:
        """`(v, i) -> m = n_v · sp`: a profile's rows positive and summing to one (default: equal at each row)."""
        profile = {} if profile is None else profile
        if not isinstance(profile, Mapping):
            raise WrongType("a share profile maps an ordinary vertex to its row of shares (a mapping)")
        out = {}
        for v, row in self.rows.items():
            sp = _one(profile[v], f"the share profile at {v!r}") if v in profile else \
                {w: Fraction(1, len(row)) for w in row}
            if set(sp) != set(row):
                raise InvalidArgument(f"the share profile at {v!r} is positive at every step {sorted(row)}")
            out.update({(v, i): float(len(row) * sp[w]) for i, w in enumerate(row)})
        for v in set(profile) - set(self.rows):
            raise InvalidArgument(f"the share profile is given at {v!r}, which is not an ordinary vertex: share "
                                  "one at its single production")
        return out

    def _skeleton(self, skeleton: str | None) -> str:
        if skeleton is None:
            return VERTEX if self.at_most_one_outlet else EVERY_OUTLET
        if skeleton not in (VERTEX, EVERY_OUTLET):
            raise InvalidArgument(f"skeleton is {VERTEX!r} or {EVERY_OUTLET!r}, got {skeleton!r}")
        return skeleton

    def _cover(self, refs: Mapping, what: str) -> list[Grammar]:
        """Grammars from successive starts until every vertex is a rule of one: from the program's start, then one for
        each component of the rest that no other reaches, in whatever order the vertices were given. `NotProductive`
        names a vertex with no finite derivation (the skeleton's productivity is checked at every vertex)."""
        out, seen = [], set()
        for v in (self.start, *_sources_first(refs)):
            if v not in seen:
                out.append(self._grammar(refs, v, what))
                seen |= set(out[-1].rules)
        return out

    def price(self, profile: Any = None, charge: Any = None, *, skeleton: str | None = None,
              chosen: Mapping | None = None) -> RecursivePricing:
        """The pricing of a share profile at a charge on a skeleton of the program (IX.141, IX.143(a)–(d)).

        `profile` maps an ordinary vertex to its shares on its steps, positive and summing to one (a share profile;
        every vertex not given: equal shares; share one at an outlet or a call); `charge` is positive at every
        production: None (one), a number, or a mapping keyed by a vertex (all its productions) or a step `(v, v′)`; a
        key that names neither is refused. `skeleton` defaults to `VERTEX` where every routine has at most one outlet,
        where the two skeletons are one (IX.143(a)), and to `EVERY_OUTLET` otherwise: with several outlets the program
        with the vertex skeleton's pricing output need not return (IX.143(e), IX.W95). `chosen` names, on the vertex
        skeleton only, the outlet taken at the calls into each routine (default: the routine's first outlet); a
        `chosen` on the skeleton at every outlet, or naming a routine or an outlet the program does not have, is
        refused (`InvalidArgument`).

        CHECKED on the description: every vertex of the skeleton has a finite derivation (else `NotProductive`),
        the charge is positive (at finitely many vertices a per-rule charge floor, IX.141, IX.143(b)), each row
        of the profile sums to one. GUARANTEED (`RecursivePricing.claims`), `γ_min` the least charge of the
        skeleton: on the vertex skeleton the pricing output is a proper, strictly positive law, under its tree law
        the tree from every vertex finite with probability one, its expected number of nodes at most
        `Γ̄_sp(v)/γ_min` (IX.141; the tree law, not the run of the program with these rows, which with several
        outlets may fail to return, IX.143(e)); on the skeleton at
        every outlet, or on the vertex skeleton where every routine has at most one outlet (IX.143(a)), the
        pricing output is strictly positive and the program with the priced rows (`RecursivePricing.chain`)
        returns from every vertex with probability one, its expected charge at most `Γ̄_sp(v)`, its expected
        visits at most `Γ̄_sp(v)/γ_min` (IX.143(b)), `n` times the probability of more than `n` visits at most
        `Γ̄_sp(v)/γ_min`, its expected visits to `w` at most `Γ̄_sp(v)` over the least charge at `w` (IX.143(d)).
        Nothing is installed in the program: its rows enter only through the steps they allow. The cost is one pricing
        for each group of mutually reachable vertices that no other vertex reaches, in whatever order the vertices are
        listed."""
        sk = self._skeleton(skeleton)
        refs = self._refs(sk, chosen)
        gamma, m = self._values(charge, refs, "the charge", True), self._shares(profile)
        solved, rows, priced = {}, {}, []
        for g in self._cover(refs, sk):
            p = g.price(charge={k: gamma[k] for k in gamma if k[0] in g.rule_positions},
                        shares={k: m[k] for k in m if k[0] in g.rule_positions})
            priced.append(p)
            for v in g.rules:
                solved.setdefault(v, float(p.solved_charge[v]))
                if self.kind[v] == "ordinary" and v not in rows:
                    rows[v] = {w: float(p.probabilities[(v, i)]) for i, w in enumerate(self.rows[v])}
        run = sk == EVERY_OUTLET or self.at_most_one_outlet
        claims = ["IX.141: the pricing output is a proper, strictly positive law; under its tree law the tree from "
                  "every vertex is finite with probability one, its expected number of nodes at most Γ̄_sp(v)/γ_min"
                  + ("" if run else " (the tree law, not the run of the program with these rows, which may fail to "
                                    "return: IX.143(e))")] if sk == VERTEX else []
        if run:
            claims += ["IX.143(b): the pricing output is strictly positive; the program with the priced rows returns "
                       "from every vertex with probability one; its expected charge is at most Γ̄_sp(v), its "
                       "expected visits at most Γ̄_sp(v)/γ_min" + (" (IX.143(a): the two skeletons are one)"
                                                                     if sk == VERTEX else ""),
                       "IX.143(d): n·P(more than n visits) ≤ Γ̄_sp(v)/γ_min; expected visits to w ≤ Γ̄_sp(v)/min γ at w"]
        else:
            claims.append("IX.143(e): with several outlets the program with these rows need not return (IX.W95)")
        least = {v: min(gamma[v, i] for i in range(len(refs[v]))) for v in refs}
        return RecursivePricing(self, sk, MappingProxyType(solved), MappingProxyType(rows), min(least.values()),
                                MappingProxyType(least), run, tuple(claims), tuple(priced))

    def profile_of(self, charge: Any = None, *, skeleton: str | None = None, chosen: Mapping | None = None) -> dict:
        """The share profile whose pricing output at `charge` has the program's own rows at the ordinary vertices,
        read off by the chart (`Grammar.import_probabilities`, the package's one door for a table) on `skeleton`;
        nothing is installed. Such a profile exists exactly when the law of the rows is strictly positive and of
        finite expected charge there (on the vertex skeleton the chart's bijection, IX.23(c); on the skeleton at
        every outlet IX.143(c)). Two refusals, never an adjustment of the rows:
        - `Refused` (certified): the law is certified critical or supercritical, or a vertex it reaches cannot finish, so it is
          not of finite expected charge and no profile prices it; on the skeleton at every outlet the message adds
          that a program which returns with probability one at finite expected visits can have rows that no profile
          prices (IX.143(f), IX.W96).
        - `Undecided` ("within rounding of the edge: not placed"): the floats cannot place the law against finite
          expected charge (its phase is not settled, or its expected size is past what double
          precision reads); nothing is claimed of whether a profile exists."""
        sk = self._skeleton(skeleton)
        refs = self._refs(sk, chosen)
        target = self.rows
        gamma = self._values(charge, refs, "the charge", True)
        law = {(v, i): (target[v][refs[v][i][0]] if self.kind[v] == "ordinary" else Fraction(1))
               for v in refs for i in range(len(refs[v]))}
        out = {}
        for g in self._cover(refs, sk):
            try:
                p = g.import_probabilities({k: float(law[k]) for k in law if k[0] in g.rule_positions},
                                           charge={k: gamma[k] for k in gamma if k[0] in g.rule_positions})
            except Refused as err:
                raise self._profile_refusal(g, law, sk, err) from err
            for v in g.rules:
                if self.kind[v] == "ordinary" and v not in out:
                    out[v] = {w: float(p.shares[(v, i)]) / len(self.rows[v]) for i, w in enumerate(self.rows[v])}
        return out

    @staticmethod
    def _profile_refusal(g: Grammar, law: Mapping, sk: str, err: Refused) -> Refused:
        """The refusal of `profile_of`: certified where the law is certified supercritical or cannot finish,
        `Undecided` ("not placed") where the floats cannot place it."""
        exact = [law[p.key] for p in g.productions]
        try:
            r = phases._phase(g, np.array([float(q) for q in exact]), exact)
        except Undecided:
            r = None
        if r is not None and r.expected_size_finite is False:
            why = ("a vertex their law there reaches cannot finish" if not r.productive else
                   f"their law there is certified {r.phase} (spectral radius "
                   f"{'one' if r.phase == 'critical' else 'certified above one'}; float estimate {r.spectral_radius!r})")
            if sk == VERTEX:
                return Refused(f"no share profile on the vertex skeleton prices these rows at this charge: {why}, so "
                               "the law is not of finite expected charge, and the profiles price exactly the strictly "
                               "positive laws of finite expected charge (IX.23(c)); the rows are not adjusted",
                               err.spectral_radius)
            return Refused(f"no share profile on the skeleton at every outlet prices these rows at this charge: {why}, "
                           "so the law is not of finite expected charge (IX.143(c)); a program can return with "
                           "probability one and still be priced by no profile on this skeleton (IX.143(f)); the rows are "
                           "not adjusted",
                           err.spectral_radius)
        return Undecided(f"within rounding of the edge: not placed: the floats cannot place the law of these rows on "
                         f"the {sk} against finite expected charge, and nothing is claimed of whether a share profile "
                         f"prices them; the rows are not adjusted ({err.reason[:120]}…)", None, err.spectral_radius)

    # -- the readings of the program's own rows ----------------------------------------------------------------

    def _vertex_law(self, v: str | None) -> tuple[Grammar, np.ndarray, Any]:
        """The vertex skeleton from `v`, the vertex law's rows on it in floats, and its phase, read at the exact rows."""
        if not self.at_most_one_outlet:
            raise Refused("the reading of the vertex law as the run's return holds where every routine has at most "
                          "one outlet (IX.127(a), (f)); IX.127(b)–(e) hold for the vertex law at every program, but "
                          "with several outlets its finite tree need not be the run's return (IX.W95): read "
                          "returning, which settles IX.273(b)'s criterion, outcome_probabilities and "
                          "conditioned_on_outlet (IX.128)")
        g = self.vertex_skeleton(v)
        exact = [self.rows[p.rule][p.body[0].name] if self.kind[p.rule] == "ordinary" else Fraction(1)
                 for p in g.productions]
        Q = np.array([float(q) for q in exact])
        try:
            return g, Q, phases._phase(g, Q, exact)
        except Undecided:
            return g, Q, None

    def _reached(self, v: str) -> list[str]:
        """The vertices a run from `v` reaches with positive probability, `v` first: the steps of an ordinary vertex, the
        inlet of a call and its return vertices at the outlets returnable from the inlet."""
        ret, seen, todo = self.returnable_outlets(), {}, [v]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen[u] = None
                if self.kind[u] == "ordinary":
                    todo += self.rows[u]
                elif self.kind[u] == "call":
                    todo += [self.inlet[u], *(rv for x, rv in self.returns[u] if x in ret[self.inlet[u]])]
        return list(seen)

    def _visits(self, vertices: list[str], t: Mapping) -> tuple[dict, sp.csr_matrix]:
        """The matrix of the visits at the table `t` on `vertices` (closed under `_reached`; IX.273): its positive entries
        `{(i, j): value}`, exactly, and the same in floats."""
        at = {u: i for i, u in enumerate(vertices)}
        M: dict[tuple[int, int], Fraction] = defaultdict(Fraction)
        for i, u in enumerate(vertices):
            if self.kind[u] == "ordinary":
                for w, p in self.rows[u].items():
                    M[i, at[w]] += p
            elif self.kind[u] == "call":
                M[i, at[self.inlet[u]]] += 1
                for x, rv in self.returns[u]:
                    if (self.inlet[u], x) in t:
                        M[i, at[rv]] += t[self.inlet[u], x]
        where = np.array(list(M), dtype=int).reshape(-1, 2).T
        return M, sp.csr_matrix(([float(x) for x in M.values()], tuple(where)), shape=(len(at), len(at)))

    def _returns_surely(self, v: str, vertices: list[str], ot: Mapping | None) -> bool | None:
        """Whether the run from `v` returns with probability one, proved, every vertex reached having a returnable outlet;
        None where neither side is. `F` is the right side of the program's equations on the returnable pairs, in fractions.

        A table `u ≥ F(u)` lies above the outcome probabilities (the least one that does): the answer is no where the row
        of `v` in it sums to less than one, and yes where its matrix of the visits has radius below one (IX.273(d2), with
        `y` the expected visits there). The tables tried are the computed `ot`, raised a little. At a program on the edge
        no such table is found, and IX.273(b3) decides at a unit return table, where a simple rational one is."""
        ret = self.returnable_outlets()
        pairs = [(u, x) for u in vertices for x in self.outlets[self.routine_of[u]] if x in ret[u]]
        at = {R: i for i, R in enumerate(pairs)}
        table = self._outcome_refs()
        terms = {R: [(refs, p) for refs, p in table[R] if p > 0 and all(S in at for S in refs)] for R in pairs}

        def F(t: Mapping) -> dict:
            return {R: sum((p * math.prod(t[S] for S in refs) for refs, p in terms[R]), 0 * p0)
                    for R, p0 in zip(pairs, t.values())}

        if ot is not None:
            J = [(float(p) * math.prod(ot[T] for T in refs[:k] + refs[k + 1:]), at[R], at[S])
                 for R in pairs for refs, p in terms[R] for k, S in enumerate(refs)]
            slopes, rows, cols = zip(*J) if J else ((), (), ())
            try:
                w = linear.resolvent_solve(sp.csr_matrix((slopes, (rows, cols)), shape=(len(pairs), len(pairs))),
                                           np.ones(len(pairs)))
            except np.linalg.LinAlgError:
                w = np.full(len(pairs), np.nan)
            for eps in INFLATIONS if np.all(np.isfinite(w) & (w >= 0.5)) else ():
                u = {R: Fraction(ot[R]) + Fraction(eps * w[i]) for R, i in at.items()}
                if all(y <= u[R] for R, y in F(u).items()):
                    if sum(u[v, x] for x in ret[v]) < 1:
                        return False
                    if phases._side_by_floats(self._visits(vertices, u)[1], 4 * U) == -1:
                        return True
        t = {(u, x): 1.0 / len(ret[u]) for u, x in pairs}  # unit rows, which F keeps
        for _ in range(200):
            t = F(t)
        unit = {R: Fraction(y).limit_denominator(DENOMINATOR) for R, y in t.items()}
        if F(unit) != unit or any(sum(unit[u, x] for x in ret[u]) != 1 for u in vertices):
            return None
        M, floats = self._visits(vertices, unit)
        labels = connected_components(floats, connection="strong")[1]
        blocks = [np.flatnonzero(labels == k) for k in range(labels.max() + 1)]
        if max(map(len, blocks)) > phases.EXACT_RULES:
            return None
        return all(phases._irreducible_side([[int(i == j) - M.get((i, j), 0) for j in b] for i in b]) <= 0 for b in blocks)

    def _returning_by_outlets(self, v: str, stuck: tuple | None = None) -> ReturnReading:
        """`returning` read off the outcome probabilities (IX.128(a)): at several outlets, or where a vertex reached cannot
        finish (`stuck`, read here where it is not given)."""
        try:
            ot = self._totals()[0]
        except Undecided:
            ot = None
        q = None if ot is None else min(1.0, math.fsum(ot[v, x] for x in self.outlets[self.routine_of[v]]))
        vertices = self._reached(v)
        if stuck is None:
            ret = self.returnable_outlets()
            stuck = tuple(u for u in vertices if not ret[u])
        surely = False if stuck else self._returns_surely(v, vertices, ot)
        return ReturnReading(v, 1.0 if surely else q, surely, None, None, surely is not None, stuck,
                             NOT_SETTLED if surely is None or (q is None and not surely) else None)

    def returning(self, v: str | None = None) -> ReturnReading:
        """The probability that the run from `v` returns (IX.127(a): `q(v)`, the least solution of the program's
        equations in `[0, 1]`, a float reading), and whether it is one: a verdict that is proved, or None.

        Where every routine has at most one outlet it is IX.127(b)'s criterion for the vertex law `Q^𝔠`: `q(v) = 1` iff
        every vertex reached from `v` can finish and the mean matrix of `Q^𝔠` on those vertices has spectral radius at most
        one (`phases.phase`, settled in exact arithmetic on the rows given where the floats cannot place the radius). With
        several outlets `q(v) = Σ_x ot(v, x)` (`outcome_probabilities`), and the verdict is IX.273's, read at a table
        checked in fractions; `phase` and `spectral_radius`, the vertex law's, are None. Where a vertex reached from
        `v` cannot finish (`cannot_finish`), `q(v) < 1` (IX.127(b)) and `probability` is its value all the same. Where no
        verdict is reached `returns_with_probability_one` is None and `reason` is "within the floats' tolerance of the
        edge: not settled"."""
        v = self._vertex(v)
        if not self.at_most_one_outlet:
            return self._returning_by_outlets(v)
        try:
            g, _, r = self._vertex_law(v)
        except NotProductive as err:
            return self._returning_by_outlets(v, tuple(err.rules))
        if r is None:
            return ReturnReading(v, None, None, None, None, False, (), NOT_SETTLED)
        surely = r.finishes_with_probability_one
        return ReturnReading(v, float(r.finishing[g.start_index]), surely, r.phase, r.spectral_radius, r.certified, (),
                             NOT_SETTLED if surely is None else None)

    def reward(self, v: str | None = None, reward: Any = None) -> RewardReading:
        """`Γ̄^γ_{Q^𝔠}(v)`, the expected reward `γ ≥ 0` summed over the tree of the vertex law from `v`, finished or
        not (IX.127(c); `reward` None: one per node, the expected size), read as the run's expected total reward, and
        its expected number of visits, where the run returns with probability one (`returns_with_probability_one`,
        IX.127(b)). Computed in floats as `Σ_k M^k d` where the law is subcritical on the vertices reached
        (`phases.phase`), losing digits as it nears critical: `certified` speaks of the phase, not of the value, whose
        relative error is about that of a double times the expected size. Where the law is proved not subcritical, the
        expected size is infinite (I.42(b), I.20(a)) and so is a reward positive at
        every production; a reward with a zero there is refused. Where neither is settled, or the law lies too close
        to critical for the solve to have digits, `value` is None and `reason` "within the floats' tolerance of the edge: not settled". Every routine has at most one outlet (else `Refused`); a vertex reached
        from `v` that cannot finish raises `NotProductive` naming it (`returning` reports it in `cannot_finish`)."""
        v = self._vertex(v)
        g, Q, r = self._vertex_law(v)
        if r is None:
            return RewardReading(v, None, None, None, False, NOT_SETTLED)
        gamma = self._values(reward, {u: [()] * int(g.n[g.rule_index(u)]) for u in g.rules}, "the reward", False)
        gam = np.array([gamma[p.key] for p in g.productions])
        value = _expected(g, Q, gam, r, f"the reward from {v!r}")
        surely = r.finishes_with_probability_one
        return RewardReading(v, value, surely, r.phase, r.certified, NOT_SETTLED if value is None or surely is None else None)

    def conditioned_on_returning(self, v: str | None = None) -> ConditionedRows:
        """IX.127(d): the conditioned law of `Q^𝔠` at `q` on the vertices with `q > 0` (IX.D32), whose tree law from
        `v` is that of `Q^𝔠` conditioned on a finite tree: the program conditioned on returning. Rows at the
        ordinary vertices reached from `v` with `q > 0`, `{u: {u′: probability}}` (`finishing.conditioned_law`);
        a reading, never installed, returned as a read-only mapping whose `reason` is None, or "within the floats'
        tolerance of the edge: not settled" where the phase of `Q^𝔠` is not settled. A step to a vertex that cannot
        finish has probability zero there, and that vertex no row. `Refused` where `q(v) = 0` or a routine has
        several outlets."""
        v = self._vertex(v)
        try:
            g, Q, r = self._vertex_law(v)
        except NotProductive:
            return self._conditioned_past_the_stuck(v)
        if r is None:
            raise Undecided(f"the program conditioned on returning from {v!r}: {NOT_SETTLED}")
        if r.finishing[g.start_index] <= 0:
            raise Refused(f"the run from {v!r} returns with probability zero: no law is conditioned there (IX.127(d))")
        Qc = finishing.conditioned_law(g, Q, r.failure)
        rows = {u: {} for u in g.rules if self.kind[u] == "ordinary" and r.finishing[g.rule_index(u)] > 0}
        for p, q in zip(g.productions, Qc):
            if p.rule in rows:
                rows[p.rule][p.body[0].name] = float(q)
        return ConditionedRows(MappingProxyType({u: MappingProxyType(row) for u, row in rows.items()}),
                               NOT_SETTLED if r.finishes_with_probability_one is None else None)

    def _conditioned_past_the_stuck(self, v: str) -> ConditionedRows:
        """`conditioned_on_returning` where some vertex reached cannot finish: the rows of the outcome table conditioned on
        the one outlet of each routine (IX.128(b), at `ot(v, x) = q(v)`, IX.127(f))."""
        ot, conditioned = self._totals()
        outlet = {u: next(iter(self.outlets[r]), None) for u, r in self.routine_of.items()}
        if not ot.get((v, outlet[v]), 0.0) > 0:
            raise Refused(f"the run from {v!r} returns with probability zero: no law is conditioned there (IX.127(d))")
        rows, todo = {}, [(v, outlet[v])]
        while todo:
            R = todo.pop()
            if R[0] in rows:
                continue
            steps = conditioned[R]
            rows[R[0]] = dict.fromkeys(self.rows.get(R[0], ()), 0.0)
            if self.kind[R[0]] == "ordinary":
                rows[R[0]].update({refs[0][0]: q for refs, q in steps})
            todo += [S for refs, _ in steps for S in refs]
        return ConditionedRows(MappingProxyType({u: MappingProxyType(row) for u, row in rows.items()
                                                 if self.kind[u] == "ordinary"}), None)

    def _totals(self) -> tuple[dict, dict]:
        """`ot` on the outlet part (IX.128(a)): certified least solutions by `named.log_tree_total`, zero at the pairs
        with no finished derivation; and the rows the program conditioned on its outlet gives (IX.128(b))."""
        if "totals" in self._cache:
            return self._cache["totals"]
        table = {R: ps for R, ps in self._outcome_refs().items() if R[1] != NR}
        pos = {R: i for i, R in enumerate(table)}
        prods = [(pos[R], [pos[S] for S in refs]) for R, ps in table.items() for refs, _ in ps]
        depth = productivity(reference_counts([refs for _, refs in prods], len(table)),
                             np.array([r for r, _ in prods], dtype=int), len(table))[0]
        live = {R: None for R, d in zip(table, depth) if d > 0}  # the pairs with a finished derivation, in order
        refs = {_pair(*R): [refs for refs, _ in ps if all(S in live for S in refs)] for R, ps in table.items() if R in live}
        value = {_pair(*R): [w for refs, w in ps if all(S in live for S in refs)] for R, ps in table.items() if R in live}
        ot, rows, pair = dict.fromkeys(table, 0.0), {}, {_pair(*R): R for R in live}
        if live:  # one system over all the pairs, whatever their order: a rule of its own references every one
            rules = {ROOT: [[Ref(r)] for r in refs]}
            rules.update({r: [[Ref(_pair(*S)) for S in b] for b in bs] for r, bs in refs.items()})
            g = Grammar(rules, start=ROOT)
            with np.errstate(divide="ignore"):
                logw = np.log(np.array([1.0 if p.rule == ROOT else float(value[p.rule][p.index]) for p in g.productions]))
            L = named.log_tree_total(g, logw, "the outcome probabilities", zero="allow").log
            logq = named.log_named_rows(g, logw, L)
            ot.update({pair[r]: float(np.exp(L[k])) for k, r in enumerate(g.rules) if r != ROOT})
            for j, p in enumerate(g.productions):
                if p.rule != ROOT:
                    rows.setdefault(pair[p.rule], []).append((tuple(pair[s.name] for s in p.body),
                                                              float(np.exp(logq[j]))))
        self._cache["totals"] = (ot, rows)
        return ot, rows

    def outcome_probabilities(self) -> OutcomeProbabilities:
        """IX.128(a): `ot(v, x)` for every vertex `v` and outlet `x` of its routine, the least solution in `[0, ∞]`
        of the outcome table's system on the outlet part (the program's equations in the pairs; certified by
        `named.log_tree_total`), the sum over the finished derivations of the products of the table's values;
        `Σ_x ot(v, x) ≤ 1`, and `ot(v, NR) = 1 − Σ_x ot(v, x)` is the probability that the run never returns
        (computed so, held in `[0, 1]`). At most one outlet per routine this is `q(v)` (IX.127(f)). With several
        outlets whether `ot(v, NR)` is zero cannot be read off the last digits of these floats: `returning(v)` settles it
        (IX.273(b)).
        Raises `Undecided` (from `named.log_tree_total`) where the tree total of the outcome table is not placed
        within rounding (its system critical or too close to critical for double precision): nothing is claimed
        there (IX.W73 within about 1e-7 of its edge)."""
        ot, _ = self._totals()
        table = {}
        for v in self.kind:
            row = {x: ot[v, x] for x in self.outlets[self.routine_of[v]]}
            row[NR] = min(1.0, max(0.0, 1.0 - sum(row.values())))
            table[v] = MappingProxyType(row)
        return OutcomeProbabilities(MappingProxyType(table), self.at_most_one_outlet)

    def conditioned_on_outlet(self, v: str, x: str, reward: Any = None) -> OutletConditioned:
        """IX.128(b), (d): the program from `v` conditioned to return by the outlet `x`, the law of the outcome
        table's rows conditioned at `ot` on the pairs with `ot > 0` (a law that finishes; a reading, never
        installed), its rows at the pairs reached (`{(u, x′): [(referenced pairs, probability)]}`), and its expected
        reward (one per node by default: the expected size, the expected visits of the run given that it returns
        by `x`), each node charged the reward of its vertex's production, finite or not (infinite where the law is
        not subcritical and the reward positive; refused with a zero reward there). `Refused` where `ot(v, x) = 0`.
        Raises `Undecided` where the tree total of the outcome table is not placed within rounding
        (`named.log_tree_total`, as `outcome_probabilities`): nothing is claimed there. That refusal comes before
        the conditioned law's phase is read; should that phase still read critical, uncertified, the expected
        reward is refused with `Undecided` too, never given as a value."""
        self._known_keys(reward, "the reward")
        v, xs = self._vertex(v), self.outlets[self.routine_of[self._vertex(v)]]
        if not isinstance(x, str) or x not in xs:
            raise UnknownName(x, xs, f"outlet of the routine of {v!r},")
        ot, rows = self._totals()
        if ot[v, x] <= 0:
            raise Refused(f"the run from {v!r} returns by {x!r} with probability zero (IX.128(b) conditions where "
                          "ot > 0)")
        reached, todo = {}, [(v, x)]
        while todo:
            R = todo.pop()
            if R not in reached:
                reached[R] = [(refs, q) for refs, q in rows[R] if q > 0]
                todo += [S for refs, _ in reached[R] for S in refs]
        g = Grammar({_pair(*R): [[Ref(_pair(*S)) for S in refs] for refs, _ in ps] for R, ps in reached.items()},
                    start=_pair(v, x))
        back = {_pair(*R): R for R in reached}
        Q = np.array([reached[back[p.rule]][p.index][1] for p in g.productions])
        gam = []
        for p in g.productions:  # each node charged the reward of its vertex's production (IX.128(d))
            u = back[p.rule][0]
            gam.append(self._value(reward, u, back[p.body[0].name][0] if self.kind[u] == "ordinary" else None,
                                   "the reward"))
        r = phases.phase(g, Q)
        if phases._measured_side(g, Q) is None:  # these rows are computed, not given: nothing exact settles them
            raise Undecided(f"the reward from ({v}, {x}): {NOT_SETTLED}", None, r.spectral_radius)
        value = _expected(g, Q, np.array(gam), r, f"the reward from ({v}, {x})")
        return OutletConditioned(v, x, ot[v, x], MappingProxyType(reached), value)


def _sources_first(refs: Mapping[str, Any]) -> list[str]:
    """The names of `refs` (`name -> [tuple of names referenced]`) in an order in which the first name not reached
    from those before it lies in a component that no other name left reaches: the reverse of the order in which a
    depth-first walk leaves them."""
    done, left = set(), []
    for start in refs:
        if start in done:
            continue
        done.add(start)
        stack = [(start, iter([w for body in refs[start] for w in body]))]
        while stack:
            v, rest = stack[-1]
            w = next((u for u in rest if u not in done), None)
            if w is None:
                left.append(v)
                stack.pop()
            else:
                done.add(w)
                stack.append((w, iter([u for body in refs[w] for u in body])))
    return left[::-1]


def _expected(g: Grammar, Q: np.ndarray, gam: np.ndarray, r: Any, what: str) -> float | None:
    """`Σ_k M^k d` at the start of `g` where `phases` reads the law subcritical; None where that is not
    settled, or only by exact arithmetic, the solve in floats having no digits there; ∞ for a positive reward where the law is certified not subcritical."""
    if r.expected_size_finite is None or (r.expected_size_finite and phases._measured_side(g, Q) is None):
        return None
    if r.expected_size_finite:
        M = linear.mean_matrix(g, Q, sparse=True)
        d = np.bincount(g.prod_rule, Q * gam, minlength=len(g.rules))
        return float(linear.resolvent_solve(M, d, parts=linear.blocks(g))[g.start_index])
    if np.all(gam[Q > 0] > 0):
        return math.inf
    raise Refused(f"{what}: the law is not subcritical there (its expected size is infinite) and the reward is zero "
                  "at some production: the expected reward is not computed")


class ConditionedRows(Mapping):
    """IX.127(d)'s rows (`conditioned_on_returning`), a read-only mapping `{u: {u′: probability}}`; `reason` None,
    or "within the floats' tolerance of the edge: not settled" where the phase of the law conditioned is not."""

    def __init__(self, rows: Mapping, reason: str | None):
        self._rows, self.reason = rows, reason

    def __getitem__(self, u: str) -> Mapping:
        return self._rows[u]

    def __iter__(self):
        return iter(self._rows)

    def __len__(self) -> int:
        return len(self._rows)

    def __repr__(self) -> str:
        return f"ConditionedRows({dict(self._rows)!r}, reason={self.reason!r})"


@dataclass(frozen=True)
class OutcomeSkeleton:
    """IX.D39's outcome skeleton from a pair: `grammar` (rule `"(v, o)"`), `values[(rule, i)]` the outcome table's
    value at each production (exact, read, never installed), `pairs[rule]` the pair `(v, o)` of each rule."""

    grammar: Grammar
    values: Mapping
    pairs: Mapping


@dataclass(frozen=True)
class RecursivePricing:
    """A share profile priced on a skeleton of a program (IX.141, IX.143). `solved_charge[v]` is `Γ̄_sp(v)`,
    `rows[v][v′]` the pricing output at the step `v → v′`, `least_charge` `γ_min` over every production,
    `least_charge_at[w]` the least charge at `w`; `returns` says whether IX.143(b)–(d) are claimed (on the skeleton at
    every outlet, or at most one outlet per routine); `claims` lists what is guaranteed, with clauses; `priced` the
    package's `PricedGrammar`s that cover the vertices (one per start, `start` first)."""

    program: RecursiveChain
    skeleton: str
    solved_charge: Mapping
    rows: Mapping
    least_charge: float
    least_charge_at: Mapping
    returns: bool
    claims: tuple
    priced: tuple

    def expected_size(self, v: str) -> float:
        """The expected number of nodes of the tree of the pricing output from `v` (`PricedGrammar.expected_size`
        on the first of `priced` that has `v`); on the vertex skeleton at most `expected_nodes_bound(v)` (IX.141)."""
        v = self.program._vertex(v)
        return next(p for p in self.priced if v in p.grammar.rule_positions).expected_size(start=v)

    def expected_nodes_bound(self, v: str) -> float:
        """`Γ̄_sp(v)/γ_min`: on the vertex skeleton it bounds the expected nodes of the tree (IX.141); where
        `returns`, the expected visits of the run (IX.143(b))."""
        return self.solved_charge[self.program._vertex(v)] / self.least_charge

    def _run(self, what: str) -> None:
        if not self.returns:
            raise Refused(f"{what} is IX.143's, on the skeleton at every outlet: on the vertex skeleton with several "
                          "outlets the program with these rows need not return (IX.143(e))")

    def tail_bound(self, v: str, n: int) -> float:
        """IX.143(d): a bound on the probability that the run from `v` returns after more than `n ≥ 1` visits,
        `Γ̄_sp(v)/(n γ_min)`."""
        self._run("the tail bound")
        if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or n < 1:
            raise InvalidArgument(f"n is a positive int, got {n!r}")
        return self.expected_nodes_bound(v) / int(n)

    def visits_bound(self, v: str, w: str) -> float:
        """IX.143(d): a bound on the expected visits to `w` of the run from `v`, `Γ̄_sp(v)` over the least charge
        at `w`."""
        self._run("the bound on the visits to a vertex")
        return self.solved_charge[self.program._vertex(v)] / self.least_charge_at[self.program._vertex(w)]

    def chain(self) -> RecursiveChain:
        """`𝔠_{P_sp}` (IX.D49): the program's routines, kinds, inlets and return vertices with the pricing output's
        rows at the ordinary vertices; a new program, read; nothing is installed in the original."""
        prog = self.program
        routines: dict[str, dict] = {r: {} for r in prog.outlets}
        for v, k in prog.kind.items():
            routines[prog.routine_of[v]][v] = (dict(self.rows[v]) if k == "ordinary" else OUTLET if k == "outlet"
                                               else Call(prog.inlet[v], dict(prog.returns[v])))
        return RecursiveChain(routines, prog.start)


@dataclass(frozen=True)
class ReturnReading:
    """`RecursiveChain.returning` at `vertex` (IX.127(a), (b); IX.273 at several outlets): `probability` the float reading
    of `q(v)` (None where the floats settle on none), `returns_with_probability_one` whether it is one (proved; None where
    not settled), `phase` and `spectral_radius` of the vertex law on the vertices reached (None at several outlets and
    where one of them cannot finish), `certified` whether the verdict is proved, `cannot_finish` the
    vertices reached that cannot finish, `reason` "within the floats' tolerance of the edge: not settled" where the
    verdict or the value is missing, else None."""

    vertex: str
    probability: float | None
    returns_with_probability_one: bool | None
    phase: str | None
    spectral_radius: float | None
    certified: bool
    cannot_finish: tuple
    reason: str | None = None


@dataclass(frozen=True)
class RewardReading:
    """IX.127(c) at `vertex`: `value` a float reading of the expected reward over the tree (∞ where proved infinite; None
    where not settled), read as the run's where `returns_with_probability_one`; `certified`: the phase is proved, NOT the
    digits of the value, which near critical are fewer than a double's (`reward`); `phase`, `reason` as in `ReturnReading`.
    `scfg.measure.expected_size_bracket` of the rows' own pricing (`profile_of`, `price`) encloses the expected size."""

    vertex: str
    value: float | None
    returns_with_probability_one: bool | None
    phase: str | None
    certified: bool
    reason: str | None = None


@dataclass(frozen=True)
class OutcomeProbabilities:
    """IX.128(a): `table[v][o]`, `ot(v, o)` for every outlet `o` of `v`'s routine and `NR`. `one_outlet`: every
    routine has at most one outlet, where `ot(v, x) = q(v)` (IX.127(f)); the values are floats, and `returning`
    settles whether `ot(v, NR)` is zero."""

    table: Mapping
    one_outlet: bool


@dataclass(frozen=True)
class OutletConditioned:
    """IX.128(b), (d): the program from `vertex` conditioned to return by `outlet` (probability `ot`): `rows` at
    the pairs reached, `expected` its expected reward (∞ where infinite)."""

    vertex: str
    outlet: str
    ot: float
    rows: Mapping
    expected: float
