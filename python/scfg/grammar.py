"""Grammar, Production, Ref: construction, preconditioning and the gate (the productivity test).

A `Grammar` is a start rule and its rules, each an ordered list of productions; a production's body
is a sequence of tokens (`str`) and references (`Ref`). Construction runs the gate, so every
`Grammar` value is admissible as far as the skeleton goes (I.D5; the positivity of a charge is checked with the charge):
1. every reference names a defined rule, every cost is finite and `≥ 0` (else `GrammarError`);
2. rules the start does not reach are removed and listed in `g.pruned` (preconditioning, I.D2);
3. every remaining rule has a finite derivation (else `NotProductive`, naming the rules; I.D1, I.2).
A rule with no productions is simply a rule that is not productive: pruned if unreachable, refused if not.

A production's *content* (`ProductionContent`: its tokens, cost, label and number of references) is
what a data charge reads; it carries no rule name and no reference, which is what makes such a charge
local, naming invariant and merge invariant (I.D4).

## Implements
I.D1, I.D2, I.D5 (the charge-free clauses; positivity of the charge is checked in
`charge.py`); the restriction path of I.D13 / I.23(b) used by masks and by IMPORT's support (I.27(a)).

## Scope
No charges, shares or pricing here; `price` and `import_probabilities` delegate to the modules that
own them, and the readers and writers to `parse.py` (all imported lazily through `_layer`, so the
layers run downward). Two grammars are equal when they have the same start and the same productions.
"""

from __future__ import annotations

import importlib
import math
from collections.abc import Iterable, Mapping, Sequence, Set
from types import MappingProxyType, ModuleType
from typing import Any

import numpy as np
import scipy.sparse as sp

from . import graph
from ._frozen import set_frozen
from .errors import GrammarError, InvalidArgument, NotProductive, UnknownName, WrongType
from .maps import LogNamedArray, LogProductionMap, NamedArray, ProductionMap
from .production import Body, Production, ProductionContent, ProductionKey, Ref  # noqa: F401  (re-exported)


def _layer(name: str) -> ModuleType:
    """A module of a higher layer (`parse`, `priced`), imported when first needed."""
    return importlib.import_module(f"{__package__}.{name}")


class Grammar:
    """An admissible context-free grammar (the clauses of I.D5 on the skeleton), immutable.

    Build it with `Grammar(rules, start=None)`: `rules` maps each rule name to its productions, each
    a sequence of symbols (`str` token or `Ref`), or a pair `(symbols, {"cost": c, "label": l})`.
    The start defaults to the first rule. `Grammar.from_text`, `from_dict`, `from_json` and `load`
    read the other forms.

    Numerical views (rules and productions in the order of `rules` and `productions`):
    `n` (production count per rule), `C` (`C[p, S] = c_p(S)`), `prod_rule` (rule index of each
    production), `condensation` (components bottom-up), `component_of` (the position in `condensation`
    of each rule's component), `stays` (stay mask over productions),
    `C_cut` (the references of the cut skeleton: `C` with every reference across a component boundary
    deleted, I.D14).

    The references are kept as sparse CSR matrices, `C_sparse` and `C_cut_sparse`, which every
    operator reads (`references()`). `C` and `C_cut` are the same as dense integer arrays,
    `productions × rules`, for a caller who wants them, built on first use; `dense` says whether the
    grammar is within `DENSE_LIMIT` entries, where such a view is small. `systems.pieces` keeps the
    components as its `Piece`s with the grammar, also on first use.
    """

    def __init__(self, rules: Mapping[str, Sequence[Any]], start: str | None = None):
        start, normal = _normalised(rules, start)
        kept = _reached(normal, start)
        _gate(normal, kept)
        self._install(start, normal, kept, pruned=[name for name in normal if name not in kept])

    def _install(
        self, start: str, normal: Mapping[str, list[Any]], kept: list[str], pruned: list[str]
    ) -> None:
        """Set the fields and the cached numerical views of a gated grammar."""
        positions = {name: k for k, name in enumerate(kept)}
        prods = tuple(
            Production(name, i, body, cost, label)
            for name in kept
            for i, (body, cost, label) in enumerate(normal[name])
        )
        C, rule_of = _arrays([(p.rule, p.body) for p in prods], positions)
        dense = len(prods) * len(kept) <= DENSE_LIMIT
        self._set("start", start)
        self._set("rules", tuple(kept))
        self._set("productions", prods)
        self._set("pruned", tuple(pruned))
        self._set("rule_positions", MappingProxyType(positions))
        self._set(
            "production_positions", MappingProxyType({p.key: k for k, p in enumerate(prods)})
        )
        by_rule: dict[str, list[Production]] = {name: [] for name in kept}
        for p in prods:
            by_rule[p.rule].append(p)
        self._set("_rule_productions", tuple(tuple(by_rule[name]) for name in kept))
        self._set("C_sparse", C)
        self._set("dense", dense)
        self._set("prod_rule", _frozen(rule_of))
        self._set("n", _frozen(np.bincount(rule_of, minlength=len(kept))))
        self._set("cost", _frozen(np.array([p.cost for p in prods], dtype=float)))
        self._set("condensation", graph.condensation(C, rule_of, len(kept)))
        self._set("component_of", _frozen(graph.component_of(self.condensation, len(kept))))
        self._set("stays", _frozen(graph.stays(C, rule_of, self.condensation)))
        self._set("C_cut_sparse", graph.cut_references(C, rule_of, self.condensation))

    def __getattr__(self, name: str) -> Any:
        """The dense views of a large grammar, built on first use (`C`, `C_cut`)."""
        if name in ("C", "C_cut") and "C_sparse" in self.__dict__:
            value = _frozen(self.__dict__[name + "_sparse"].toarray())
            self._set(name, value)
            return value
        raise AttributeError(f"{type(self).__name__!r} object has no attribute {name!r}")

    def references(self, cut: bool = False) -> sp.csr_matrix:
        """`C` (or `C_cut`) as the sparse CSR matrix: what every operator reads (`references() @ x`,
        row selection), whatever the grammar's size; the dense views are for a caller who asks."""
        return self.C_cut_sparse if cut else self.C_sparse

    # -- pickling ---------------------------------------------------------------------------------

    def __getstate__(self) -> dict[str, Any]:
        """The start, the rules and the productions (with what CONSTRAIN noted, when it built this
        grammar): the numerical views are rebuilt from them."""
        return {name: self.__dict__[name] for name in ("start", "rules", "productions", "pruned", "_constrained")
                if name in self.__dict__}

    def __setstate__(self, state: dict[str, Any]) -> None:
        normal: dict[str, list[Any]] = {name: [] for name in state["rules"]}
        for p in state["productions"]:
            normal[p.rule].append((p.body, p.cost, p.label))
        self._install(state["start"], normal, list(state["rules"]), list(state["pruned"]))
        if "_constrained" in state:
            self._set("_constrained", state["_constrained"])

    # -- immutability ---------------------------------------------------------------------------

    def _set(self, name: str, value: Any) -> None:
        set_frozen(self, **{name: value})

    def __setattr__(self, name: str, value: Any) -> None:
        raise AttributeError("Grammar is immutable")

    def __eq__(self, other: object) -> bool:
        return (
            isinstance(other, Grammar)
            and self.start == other.start
            and self.productions == other.productions
        )

    def __hash__(self) -> int:
        return hash((self.start, self.productions))

    # -- addressing -----------------------------------------------------------------------------

    def rule_index(self, name: str) -> int:
        """The position of rule `name` in `rules`; `UnknownName` if there is no such rule."""
        if not isinstance(name, str):
            raise WrongType(f"a rule is named by a string, got {name!r}")
        if name not in self.rule_positions:
            raise UnknownName(name, self.rules, "rule")
        return self.rule_positions[name]

    def rule(self, name: str) -> tuple[Production, ...]:
        """The productions of rule `name`, in order."""
        return self._rule_productions[self.rule_index(name)]

    def production(self, rule: str, i: int) -> Production:
        """Production `i` of `rule`; `UnknownName` if there is no such production."""
        if (rule, i) not in self.production_positions:
            self.rule_index(rule)  # an unknown rule is reported as such
            raise UnknownName((rule, i), [p.key for p in self.rule(rule)], "production")
        return self.productions[self.production_positions[(rule, i)]]

    def component(self, rule: str) -> graph.Component:
        """The component of the condensation that holds `rule`."""
        return self.condensation[int(self.component_of[self.rule_index(rule)])]

    @property
    def start_index(self) -> int:
        """The start's position in `rules`."""
        return self.rule_positions[self.start]

    def rule_map(self, values: np.ndarray) -> NamedArray:
        """Wrap one value per rule as a name-keyed read-only map."""
        return NamedArray(self.rule_positions, values)

    def production_map(self, values: np.ndarray) -> ProductionMap:
        """Wrap one value per production as a `(rule, i)`-keyed read-only map."""
        return ProductionMap(self.production_positions, values)

    def log_rule_map(self, log_values: np.ndarray, values: np.ndarray | None = None) -> LogNamedArray:
        """Wrap positive per-rule values given by their logarithms (`values`: another float view than their
        exponentials, a bound rounded outward for one)."""
        return LogNamedArray(self.rule_positions, log_values, values)

    def log_production_map(self, log_values: np.ndarray, values: np.ndarray | None = None) -> LogProductionMap:
        """Wrap positive per-production values given by their logarithms (`values`: the float view,
        when the caller has it in better digits than `exp(log_values)`)."""
        return LogProductionMap(self.production_positions, log_values, values)

    # -- the restriction path (masks, IMPORT's support) -------------------------------------------

    def restricted(self, keep: np.ndarray) -> tuple["Grammar", np.ndarray]:
        """The grammar on the kept productions, preconditioned and gated (I.D13, I.23(b), I.27(a)).

        `keep` is a boolean mask over `productions`. Survivors keep their relative order and are
        renumbered within their rule. Rules the start no longer reaches are pruned (listed in the
        result's `pruned`); a reachable rule left not productive raises `NotProductive`.
        Returns the new grammar and, for each of its productions, its position in this grammar.
        """
        keep = np.asarray(keep)
        if keep.dtype != bool or keep.shape != (len(self.productions),):
            raise InvalidArgument(f"restricted reads a boolean mask, one entry per production ({len(self.productions)}), "
                                  f"got {keep.dtype} entries of shape {keep.shape}")
        rules: dict[str, list[Any]] = {name: [] for name in self.rules}
        origin: dict[ProductionKey, int] = {}
        for pos, p in enumerate(self.productions):
            if keep[pos]:
                origin[(p.rule, len(rules[p.rule]))] = pos
                rules[p.rule].append((p.body, {"cost": p.cost, "label": p.label}))
        restricted = Grammar(rules, start=self.start)
        return restricted, np.array([origin[p.key] for p in restricted.productions], dtype=int)

    # -- readers and writers (parse.py) --------------------------------------------------------

    @classmethod
    def from_text(cls, text: str, start: str | None = None) -> "Grammar":
        """Read the text form (`name -> alt | alt`, see "Load a grammar" in docs/GUIDE.md); the first rule is the start."""
        if not isinstance(text, str):
            raise WrongType(f"the text form is a string, got {type(text).__name__}")
        return _layer("parse").read_text(text, start=start)

    @classmethod
    def from_dict(
        cls, data: Mapping[str, Any], start: str | None = None, undefined: str = "error"
    ) -> "Grammar":
        """Read a fuzzingbook-style grammar given as a Python dict (`{"<expr>": [...], ...}`).

        A symbol spelled `<y>` with no rule `y` is an error unless `undefined="token"`.
        """
        return _layer("parse").read_json(data, start=start, undefined=undefined)

    @classmethod
    def from_json(
        cls, data: str | Mapping[str, Any], start: str | None = None, undefined: str = "error"
    ) -> "Grammar":
        """Read a fuzzingbook-style JSON grammar from a JSON string (a dict is read as `from_dict`)."""
        return _layer("parse").read_json(data, start=start, undefined=undefined)

    @classmethod
    def load(cls, path: str, start: str | None = None, undefined: str = "error") -> "Grammar":
        """Read a file: `.json` as fuzzingbook JSON, anything else as the text form.

        A missing file raises Python's `FileNotFoundError`.
        """
        return _layer("parse").load(path, start=start, undefined=undefined)

    def to_text(self) -> str:
        """The grammar in the text format, which `from_text` reads back."""
        return _layer("parse").write_text(self)

    def to_json(self) -> str:
        """The grammar as a JSON string, which `from_json` reads back."""
        return _layer("parse").write_json(self)

    def save(self, path: str) -> None:
        """Write a file: `.json` as fuzzingbook JSON, anything else as the text form."""
        _layer("parse").save(self, path)

    def __str__(self) -> str:
        return self.to_text()

    def __repr__(self) -> str:
        return (
            f"<Grammar start={self.start!r}: {len(self.rules)} rules, "
            f"{len(self.productions)} productions>"
        )

    # -- pricing (priced.py, chart.py) -----------------------------------------------------------

    def price(self, charge: Any = None, shares: Any = None, warm_start: Any = None):
        """SOLVE and PRICE (I.10, I.D8): the priced grammar at a charge and shares.

        `charge` defaults to the step charge `1 + cost`; `shares` to equal shares (the equal-share
        pricing). See `PricedGrammar`.
        """
        return _layer("priced").price(self, charge=charge, shares=shares, warm_start=warm_start)

    def import_probabilities(self, probs: Any, charge: Any = None, reading: str = "law"):
        """IMPORT (I.27, G51): a safe table whose share vector the chart reads off exactly.

        Nothing is installed but the share vector the chart reads off the law; the pricing output
        reproduces it. `reading` is "law", "frequencies" or "weights" (I.D16). A table that is not safe
        (critical, supercritical, a visited rule that cannot finish) is refused: recast it first
        (`recast`) or draw within a window at its own odds (`scfg.Drawer.window_own_odds`). See
        `chart.import_law`.
        """
        return _layer("priced").import_probabilities(self, probs, charge=charge, reading=reading)

    def recast(self, probs: Any, target: float | None = None, reading: str = "law"):
        """RECAST (I.38, G51): `(rows, report)`, the rows of the table's size-tilted reading at a size target —
        a proper, strictly positive, subcritical law on its live support, the adjusted table in the caller's
        hands before anything is installed — and what changed. See `size_tilted.recast`. Hand-back: the rows
        go back in through IMPORT (ARCHITECTURE.md, "What the program hands back")."""
        return _layer("size_tilted").recast(self, probs, target=target, reading=reading)


    def flat_base(self, charge: Any = None):
        """The flat base (I.D18): every derivation of a size equally likely, at the
        unit base's expected size. One of the named bases; `scfg.bases` says when to choose it."""
        return _layer("bases").FlatBase().build(self, charge)

    def unit_base(self, charge: Any = None):
        """The unit base (I.D18): equal shares at the unit charge, the size-balanced pricing. The
        package's default base for a bare grammar; `scfg.bases` compares the named bases."""
        return _layer("bases").UnitBase().build(self, charge)

# -- construction steps ---------------------------------------------------------------------------


def _normalised(
    rules: Mapping[str, Sequence[Any]], start: str | None
) -> tuple[str, dict[str, list[Any]]]:
    """Step 1: the start and every production as `(body, cost, label)`, references checked."""
    if not isinstance(rules, Mapping):
        raise WrongType(f"a grammar's rules are a mapping {{name: productions}}, got {type(rules).__name__}; "
                        "a grammar written as text is read by Grammar.from_text")
    names = list(rules)
    if not names:
        raise GrammarError("a grammar needs at least one rule")
    start = names[0] if start is None else start
    if not isinstance(start, str):
        raise WrongType(f"the start is the name of a rule, got {start!r}")
    if start not in rules:
        raise GrammarError(f"start rule {start!r} is not defined")
    for name in names:
        if isinstance(rules[name], (str, Ref, Mapping, Set)) or not isinstance(rules[name], Iterable):
            raise GrammarError(f"rule {name!r}: its productions are a list, got {rules[name]!r}")
    normal = {name: [_alternative(name, alt) for alt in rules[name]] for name in names}
    _check_references(normal)
    return start, normal


def _reached(normal: Mapping[str, list[Any]], start: str) -> list[str]:
    """Step 2 (preconditioning, I.D2): the rules the start reaches, in their given order."""
    names = list(normal)
    positions = {name: k for k, name in enumerate(names)}
    C, rule_of = _arrays(_flat(normal, names), positions)
    reach = graph.reachable(C, rule_of, len(names), positions[start])
    return [name for name in names if reach[positions[name]]]


def _gate(normal: Mapping[str, list[Any]], kept: list[str]) -> None:
    """Step 3 (the gate, I.2): every kept rule has a finite derivation, else `NotProductive`."""
    positions = {name: k for k, name in enumerate(kept)}
    C, rule_of = _arrays(_flat(normal, kept), positions)
    depth, _ = graph.productivity(C, rule_of, len(kept))
    stuck = [kept[k] for k in np.flatnonzero(depth < 0)]
    if stuck:
        raise NotProductive(stuck, _stuck_hint(normal, stuck))


def _stuck_hint(normal: Mapping[str, list[Any]], stuck: list[str]) -> str:
    """A plain sentence on why a stuck rule is not productive (a rule with no productions first)."""
    empty = [name for name in stuck if not normal[name]]
    if empty:
        return f"rule {empty[0]} has no productions"
    first = stuck[0]
    needs = sorted({s.name for body, _, _ in normal[first] for s in body
                    if isinstance(s, Ref) and s.name in stuck})
    return f"no production of {first} finishes without {' or '.join(needs)}"


def _flat(normal: Mapping[str, list[Any]], names: list[str]) -> list[tuple[str, Body]]:
    return [(name, body) for name in names for body, _, _ in normal[name]]


def _alternative(rule: str, alt: Any) -> tuple[Body, float, str | None]:
    """Normalise one production to `(body, cost, label)` and check its symbols and cost."""
    attrs: Mapping[str, Any] = {}
    if isinstance(alt, tuple) and len(alt) == 2 and isinstance(alt[1], Mapping):
        alt, attrs = alt
    unknown = set(attrs) - {"cost", "label"}
    if unknown:
        raise GrammarError(f"rule {rule!r}: unknown attribute(s) {sorted(unknown)}")
    if isinstance(alt, (str, Ref, Mapping, Set)) or not isinstance(alt, Iterable):  # a set has no order of symbols
        raise GrammarError(f"rule {rule!r}: a production is a sequence of symbols, got {alt!r}")
    body = tuple(alt)
    for s in body:
        if not isinstance(s, (str, Ref)):
            raise GrammarError(f"rule {rule!r}: symbol {s!r} is neither a token nor a Ref")
    given = attrs.get("cost")
    try:
        cost = 0.0 if given is None else float(given)
    except (TypeError, ValueError) as err:
        raise GrammarError(f"rule {rule!r}: a cost is a number, got {given!r}") from err
    if not (math.isfinite(cost) and cost >= 0):
        raise GrammarError(f"rule {rule!r}: cost must be finite and >= 0, got {cost}")
    return body, cost, attrs.get("label")


def _check_references(rules: Mapping[str, list[Any]]) -> None:
    undefined = [
        (name, s.name)
        for name, alts in rules.items()
        for body, _, _ in alts
        for s in body
        if isinstance(s, Ref) and s.name not in rules
    ]
    if undefined:
        listing = ", ".join(f"{ref!r} (in rule {name!r})" for name, ref in undefined)
        raise GrammarError("undefined reference(s): " + listing)


def _arrays(
    flat: list[tuple[str, Body]], positions: Mapping[str, int]
) -> tuple[sp.csr_matrix, np.ndarray]:
    """`C[p, S] = c_p(S)` (sparse CSR, int64) and the rule index of each production."""
    rule_of = np.empty(len(flat), dtype=np.int64)
    rows: list[int] = []
    cols: list[int] = []
    for p, (name, body) in enumerate(flat):
        rule_of[p] = positions[name]
        for s in body:
            if isinstance(s, Ref):
                rows.append(p)
                cols.append(positions[s.name])
    data = np.ones(len(rows), dtype=np.int64)
    C = sp.csr_matrix((data, (np.array(rows, dtype=np.int64), np.array(cols, dtype=np.int64))),
                      shape=(len(flat), len(positions)))
    C.sum_duplicates()  # a production referencing S twice: c_p(S) = 2
    return C, rule_of


DENSE_LIMIT = 4_000_000  # productions × rules past which a grammar keeps its references sparse only


def _frozen(a: np.ndarray) -> np.ndarray:
    a.flags.writeable = False
    return a
