"""THE FINITE-MACHINE WEIGHTING (VII.D31): its states, weights and runs, and the instances the program offers.

`Weighting` (the states, the start weight, the weights `w(q, p, c)`, the run weight `W(τ)` by dynamic programming
over the nodes) and its instance constructors (`of_automaton`, `of_coverage`, `of_counter`, `of_quota`,
`of_mixture`, `of_window`, `of_reach`, `of_annotation`, `of_forced`, `size_tilt`; the reading `of_synchroniser`).
Its product with a pricing, `Weighting.product`, is `structure/weighting.py`'s `WeightingProduct`; that module
re-exports `Weighting`, and its module docstring holds the mathematics.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Hashable, Iterable, Iterator, Mapping, Sequence
from typing import TYPE_CHECKING, Any

import numpy as np

from ..derivation import Derivation
from ..draw_conditioning import MAX_MEMORY, Quota
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production
from ..sample import whole_number
from .automaton import Automaton, Coverage, NodeCounter, ProductAutomaton
from .policy import pricing

if TYPE_CHECKING:
    from .weighting import WeightingProduct

__all__ = ["Weighting"]

MAX_LOG = math.log(np.finfo(float).max)


def _factor_vector(states: Sequence[Hashable], factor: Any, what: str) -> np.ndarray:
    """A factor per state, in `states` order: a mapping `{state: w}` (unlisted states weigh zero), a callable
    `state ↦ w` or a sequence; checked finite and non-negative."""
    if isinstance(factor, Mapping):
        unknown = set(factor) - set(states)
        if unknown:
            raise InvalidArgument(f"{what}: a factor on states the machine does not have: {sorted(map(str, unknown))}")
        v = np.array([float(factor.get(q, 0.0)) for q in states])
    elif callable(factor):
        v = np.array([float(factor(q)) for q in states])
    else:
        v = np.array(factor, dtype=float).ravel()
        if len(v) != len(states):
            raise InvalidArgument(f"{what}: {len(v)} factor values for {len(states)} states")
    if not np.all(np.isfinite(v)) or np.any(v < 0):
        raise InvalidArgument(f"{what}: a factor is finite and non-negative, got {v!r}")
    return v


def _logsumexp(a: np.ndarray) -> float:
    a = np.asarray(a, dtype=float)
    if a.size == 0:
        return -np.inf
    top = float(np.max(a))
    if not np.isfinite(top):
        return top
    return top + math.log(float(np.sum(np.exp(a - top))))


def from_log(log: float, what: str, logarithm: str) -> float:
    """`e^log`, refused where a finite `log` is past the largest double: `logarithm` names where to read it."""
    if MAX_LOG < log < math.inf:
        raise Refused(f"{what} is e^{log:.6g}, past the largest double; read its logarithm, `{logarithm}`")
    return math.exp(log)


def _remade(maker: str, args: tuple, kwargs: dict) -> "Weighting":
    """An instance built again from its arguments (pickle)."""
    return getattr(Weighting, maker)(*args, **kwargs)


class _Listing:
    """The transitions of an automaton's 0/1 weighting, listed over the child states asked for (all of them by
    default): one per tuple of child states, to the state the automaton steps to."""

    attained_only = False  # whether a product lists the states some derivation attains, or every state

    def __init__(self, automaton: Automaton, states: tuple[Hashable, ...]):
        self.automaton, self.states, self._declared = automaton, states, frozenset(states)

    def pools(self, production: Production, among: Sequence[Sequence[Hashable]] | None) -> list[Sequence[Hashable]]:
        return [self.states] * len(production.refs) if among is None else list(among)

    def count(self, production: Production, among: Sequence[Sequence[Hashable]] | None = None) -> int:
        """How many transitions `rows` lists."""
        return math.prod(map(len, self.pools(production, among)))

    def rows(self, production: Production, among: Sequence[Sequence[Hashable]] | None = None
             ) -> Iterator[tuple[Hashable, tuple[Hashable, ...], float]]:
        for c in itertools.product(*self.pools(production, among)):
            yield self._to(production, c), c, 1.0

    def _to(self, production: Production, c: tuple[Hashable, ...]) -> Hashable:
        q = self.automaton.step(production, c)
        if q not in self._declared:
            raise InvalidArgument(f"{self.automaton!r} steps to {q!r}, which it does not declare")
        return q


class _WindowListing(_Listing):
    """The transitions of a window on the node counter, alone or beside an event: the child states whose sizes leave a
    node of at most `most` nodes, each at the weight `weight`."""

    attained_only = True

    def __init__(self, automaton: Automaton, states: tuple[Hashable, ...], most: int, weight: float):
        super().__init__(automaton, states)
        self.most, self.weight = most, weight

    def count(self, production: Production, among: Sequence[Sequence[Hashable]] | None = None) -> int:
        ways = np.ones(1)  # by the nodes of the children so far, at most `most - 1`
        for pool in self.pools(production, among):
            ways = np.convolve(ways, np.bincount([_size(k) for k in pool], minlength=self.most))[: self.most]
        return round(ways.sum())

    def rows(self, production: Production, among: Sequence[Sequence[Hashable]] | None = None
             ) -> Iterator[tuple[Hashable, tuple[Hashable, ...], float]]:
        pools = [sorted(pool, key=_size) for pool in self.pools(production, among)]
        for c in self._within(pools, self.most - 1):
            yield self._to(production, c), c, self.weight

    def _within(self, pools: list[list[Hashable]], nodes: int) -> Iterator[tuple[Hashable, ...]]:
        """One state of each pool (sorted by size), of at most `nodes` nodes together."""
        if not pools:
            yield ()
            return
        for k in pools[0]:
            if _size(k) > nodes - (len(pools) - 1):  # each of the others has one node at least
                return
            for rest in self._within(pools[1:], nodes - _size(k)):
                yield (k, *rest)


def _size(state: Any) -> int:
    """The node count in a state of the counter, or in a pair of an event's state and the counter's."""
    return int(state[1] if isinstance(state, tuple) else state)


class OnSupport(Automaton):
    """`event`, an automaton over a caller's productions, on the grammar `support` of the kept ones: production `k`
    of `support` is read as `productions[k]`."""

    def __init__(self, event: Automaton, productions: Sequence[Production], support: Grammar):
        self.event, self.productions, self.support = event, tuple(productions), support

    def _source(self, production: Production) -> Production:
        return self.productions[self.support.production_positions[production.key]]

    @property
    def states(self) -> Any:
        return self.event.states

    def step(self, production: Production, child_states: Sequence[Hashable]) -> Hashable:
        return self.event.step(self._source(production), child_states)

    def _fold(self, production: Production) -> Any:
        return self.event._fold(self._source(production))

    def accepts(self, state: Hashable) -> bool:
        return self.event.accepts(state)

    def label(self, state: Hashable) -> str:
        return self.event.label(state)

    def __repr__(self) -> str:
        return repr(self.event)


class Weighting:
    """`Weighting(states, start_weight, weight=None, *, table=None, grammar=None, name=None)`: a finite-machine
    weighting (VII.D31).

    `states` is the finite state set `Q` (hashable values); `start_weight` the start weight `α ≥ 0` (a mapping,
    a callable or a sequence in `states` order); `weight(q, production, child_states)` the weight
    `w(q, p, c) ≥ 0`. Instead of `weight`, `table(production)` may list the positive weights of a production
    as `(q, child_states, w)` triples (an automaton lists one state per assignment); a pair listed twice adds.
    `grammar`: the grammar the weighting reads, when it reads one (the reach label, the decorated skeleton, the
    annotation, the quota law); `product` then checks the pricing is of it. A caller's weighting is a reading:
    the drawer draws only the instances the program offers (`offered`; VII.56(d)).

    Lean: `PricedGrammars.Book.ChapterVII.ofReal_runWeight_eq_tsum_rootedCopy`."""

    def __init__(self, states: Iterable[Hashable], start_weight: Any, weight: Callable | None = None, *,
                 table: Callable | None = None, grammar: Grammar | None = None, name: str | None = None):
        self.states = tuple(states)
        if not self.states:
            raise InvalidArgument("a finite-machine weighting has at least one state")
        self.index = {q: i for i, q in enumerate(self.states)}
        if len(self.index) != len(self.states):
            raise InvalidArgument("the states of a finite-machine weighting are distinct")
        if (weight is None) == (table is None):
            raise InvalidArgument("a finite-machine weighting takes its weight as `weight` or as `table`, one of them")
        self.name = name or "a finite-machine weighting"
        self.start_weight = _factor_vector(self.states, start_weight, f"the start weight of {self.name}")
        self._weight, self._table, self.grammar = weight, table, grammar
        self.automaton: Automaton | None = None  # the constraint automaton it was built from, if any
        self._cache: dict[Production, tuple] = {}
        self._read_on: _Listing | None = None  # of an automaton's weighting: how to list only what is asked
        self._made: tuple[str, tuple, dict] | None = None  # the instance and its arguments, by which it is pickled
        self.offered = False  # set by the instance constructors: a draw law the program offers (VII.56(d))
        self.reading: str | None = None  # the existing draw law an instance reproduces, in words

    def __repr__(self) -> str:
        return f"<Weighting {self.name}: {len(self.states)} states>"

    def __reduce__(self) -> tuple[Any, ...]:
        if self._made is None:  # a caller's own: pickled as any object, when its functions can be
            return super().__reduce__()
        return _remade, self._made

    # -- the weights ------------------------------------------------------------------------------------

    def transitions(self, production: Production, among: Sequence[Sequence[Hashable]] | None = None,
                    limit: float = math.inf) -> tuple[tuple[int, tuple[int, ...], float], ...]:
        """The positive weights of `production` as `(state index, child state indices, w)`, each pair once
        (cached per production). With `among`, the states each reference may take, those alone; past `limit` of them
        the listing is refused."""
        got = self._cache.get(production)
        if got is not None:
            if among is None:
                return got
            allowed = [{self.index[k] for k in pool} for pool in among]
            return tuple(t for t in got if all(i in pool for i, pool in zip(t[1], allowed)))
        if among is not None and self._read_on is None:
            self.transitions(production, limit=limit)
            return self.transitions(production, among)
        r = len(production.refs)
        acc: dict[tuple[int, tuple[int, ...]], float] = {}
        if self._table is not None:
            listed = self._table(production) if self._read_on is None else self._read_on.rows(production, among)
            for q, c, w in listed:
                if len(acc) > limit:
                    raise self._past(limit, production)
                c = tuple(c)
                if len(c) != r:
                    raise InvalidArgument(f"{self.name}: {len(c)} child states at {production.key}, which has {r} references")
                try:
                    key = (self.index[q], tuple(self.index[k] for k in c))
                except KeyError as err:
                    raise InvalidArgument(f"{self.name}: the state {err.args[0]!r} is not declared") from None
                w = float(w)
                if not (math.isfinite(w) and w >= 0):
                    raise InvalidArgument(f"{self.name}: a weight is finite and non-negative, got {w!r}")
                if w > 0:
                    acc[key] = acc.get(key, 0.0) + w
        else:
            n = len(self.states)
            for c in itertools.product(range(n), repeat=r):
                if len(acc) > limit:
                    raise self._past(limit, production)
                child = tuple(self.states[i] for i in c)
                for qi, q in enumerate(self.states):
                    w = float(self._weight(q, production, child))
                    if not (math.isfinite(w) and w >= 0):
                        raise InvalidArgument(f"{self.name}: a weight is finite and non-negative, got {w!r}")
                    if w > 0:
                        acc[(qi, c)] = w
        out = tuple((qi, c, w) for (qi, c), w in acc.items())
        if among is None:
            self._cache[production] = out
        return out

    def _past(self, limit: float, production: Production) -> Refused:
        return Refused(f"{self.name} has more than {int(limit)} transitions left to list at the production "
                       f"{production.key}, more than fit in max_memory: give it fewer states, or raise max_memory")

    def weight(self, state: Hashable, production: Production, child_states: Sequence[Hashable]) -> float:
        """`w(q, p, c)` (VII.D31)."""
        key = (self.index[state], tuple(self.index[k] for k in child_states))
        among = None if self._read_on is None else [[k] for k in child_states]
        return float(sum(w for qi, c, w in self.transitions(production, among) if (qi, c) == key))

    # -- the run weight (VII.D31) -----------------------------------------------------------------------

    def _node_logs(self, derivation: Derivation) -> np.ndarray:
        """`ln V(q)` at the root of `derivation`, `V(q)` the sum over the runs below with the root at `q` of the
        product of the weights (children first, in log scale per node)."""
        nodes = list(derivation.nodes())
        value: dict[int, np.ndarray] = {}
        for node in reversed(nodes):  # children before parents
            kids = [value[id(c)] for c in node.children]
            terms: dict[int, list[float]] = {}
            among = (None if self._read_on is None
                     else [[self.states[i] for i in np.flatnonzero(k > -np.inf)] for k in kids])  # the runs below
            for qi, c, w in self.transitions(node.production, among):
                t = math.log(w) + sum(float(k[j]) for k, j in zip(kids, c))
                if t > -np.inf:
                    terms.setdefault(qi, []).append(t)
            v = np.full(len(self.states), -np.inf)
            for qi, ts in terms.items():
                v[qi] = _logsumexp(np.array(ts))
            value[id(node)] = v
        return value[id(derivation)]

    def log_run_weight(self, derivation: Derivation) -> float:
        """`ln W(τ)` (`-inf` where no run has positive weight)."""
        v = self._node_logs(derivation)
        with np.errstate(divide="ignore"):
            return _logsumexp(np.log(self.start_weight) + v)

    def run_weight(self, derivation: Derivation) -> float:
        """`W(τ) = Σ_runs α(root state)·Π_nodes w(q_u, p_u, c_u)`, the sum over the runs of `τ` by dynamic
        programming over its nodes (VII.D31: the fibre mass of the rooted labelled copy's
        table over the labelled derivations that forget to `τ`). Refused past the largest double, where
        `log_run_weight` has it.

        Lean: `PricedGrammars.Book.ChapterVII.ofReal_runWeight_eq_tsum_rootedCopy`."""
        return from_log(self.log_run_weight(derivation), f"{self.name}: the run weight", "log_run_weight(derivation)")

    # -- the product (VII.56(a)) ------------------------------------------------------------------------

    def product(self, priced: Any, max_memory: float | None = MAX_MEMORY) -> "WeightingProduct":
        """The product of this weighting with `priced`'s output (VII.56(a)): the labelled-copy table `P·w` with `α`
        as the root's row, the certified copy totals `Z_q(R)`, the total `Z`, the start law, the trim part, the refusal at `Z = 0` and the size-weighted
        check (`WeightingProduct`). It lists every transition, up to `|Q|^r` at a production of `r` references: past
        `max_memory` bytes by their estimate (None: no limit) it is refused with the numbers.

        Lean: `PricedGrammars.Book.ChapterVII.rootedProductTable_root_eq_startLaw`,
        `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_trim_theory`."""
        from .weighting import WeightingProduct

        return WeightingProduct(priced, self, max_memory)

    # -- the instances (VII.56(c)) ----------------------------------------------------------------------

    def _offer(self, reading: str, maker: str, *args: Any, **kwargs: Any) -> "Weighting":
        self.offered, self.reading, self._made = True, reading, (maker, args, kwargs)
        return self

    @classmethod
    def of_automaton(cls, automaton: Automaton, factor: Any = None) -> "Weighting":
        """The 0/1 weighting of a constraint automaton (VII.D31 with VII.D10): states the
        automaton's, weight `[δ(p, c) = q]`, start weight `[q accepting]`, times `factor(q)` when a factor on the
        accepting states is given (VII.50). One run per derivation; `W(τ) = [τ accepted]·factor(state of τ)`.
        Without a factor its image is the conditional law given acceptance, `Z = P(A)` (CONSTRAIN, VII.25(d),
        VII.46(c)).

        Lean: `PricedGrammars.Book.ChapterVII.ofAutomaton_productTable_eq_maskedTable`,
        `PricedGrammars.Book.ChapterVII.ofAutomaton_conditional_theory`."""
        if not isinstance(automaton, Automaton):
            raise WrongType(f"of_automaton reads an Automaton, not {type(automaton).__name__}")
        states = tuple(automaton.states)
        accepting = np.array([bool(automaton.accepts(q)) for q in states], dtype=float)
        start = accepting if factor is None else accepting * _factor_vector(states, factor, f"the factor of {automaton!r}")
        what = "the conditional law given acceptance" if factor is None else "the regular mixture"
        listing = _Listing(automaton, states)
        w = cls(states, start, table=listing.rows, name=f"the 0/1 weighting of {automaton!r}")
        w._read_on = listing
        w.automaton = automaton  # whose names a product checks against its grammar
        return w._offer(what, "of_automaton", automaton, factor)

    @classmethod
    def of_coverage(cls, rules: Any) -> "Weighting":
        """The coverage automaton's 0/1 weighting (VII.49):
        `Z = P(every rule of rules occurs)`, the image the conditional law given that event.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_coverage_theory`,
        `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_coverageOf_theory`."""
        w = cls.of_automaton(Coverage(rules))
        w.name = f"the coverage weighting of {Coverage(rules).rules}"
        return w._offer("the coverage law", "of_coverage", rules)

    @classmethod
    def of_counter(cls, frontier: int, factor: Any = None) -> "Weighting":
        """The node counter of cap `𝒥 = frontier` (V.D16), every class accepting, at the class factor `f`
        (`factor`, per class `1..𝒥`; default one): one run per derivation, `W(τ) = f(min(|τ|, 𝒥))`, `Z =
        Σ_k f(k)·P_𝒜(s, k)`, the image the member of the truncated family at `f` — the stage law (VII.46(a),
        V.30(c)); at `f ≡ 1`, `W ≡ 1`, `Z = 1` and the image is `P`.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_nodeCounter_theory`,
        `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_nodeCounterAt_theory`."""
        counter = NodeCounter(frontier)
        w = cls.of_automaton(counter, None if factor is None else factor)
        w.name = f"the node counter of cap {counter.frontier}"
        return w._offer("the stage law at the class factor", "of_counter", frontier, factor)

    @classmethod
    def of_quota(cls, priced: Any, q: Any) -> "Weighting":
        """The quota law (VII.48(c)): the node counter of cap `𝒥 = len(q)` at the factor
        `g(k) = q_k / P_𝒜(s, k)`, total one, the image's size law `q` exactly. Refused where `q_k > 0` on a class
        of no base mass.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_quota_theory`."""
        from .automaton_draw import FoldTables

        vec = (q if isinstance(q, Quota) else Quota(q)).vector()
        counter = NodeCounter(len(vec))
        tables = FoldTables(priced, counter)
        priced = tables.priced
        log_mass = tables.log_beta[priced.grammar.start_index]
        for k in np.flatnonzero(vec > 0):
            if log_mass[k] == -np.inf:
                raise Refused(f"a quota on the size class {k + 1}, where the base puts no mass (VII.48(c))")
            if math.log(vec[k]) - log_mass[k] > MAX_LOG:
                raise Refused(f"a quota on the size class {k + 1}, where the base's mass is e^{log_mass[k]:.6g}: the "
                              "factor q_k / P(s, k) is past the largest double")
        with np.errstate(divide="ignore"):
            g = np.exp(np.where(vec > 0, np.log(vec) - log_mass, -np.inf))
        w = cls.of_automaton(counter, g)
        w.name, w.grammar = f"the quota weighting at {tuple(float(x) for x in vec)}", priced.grammar
        return w._offer("the quota law", "of_quota", priced, q)

    @classmethod
    def of_mixture(cls, automaton: Automaton, factor: Any) -> "Weighting":
        """The factor on accepting states (VII.50): the automaton's 0/1 weighting with
        start weight `w(q)` on its accepting states; the image gives `τ` evaluating to `q` the mass
        `w(q)·P(τ) / Σ_{q′} w(q′)·P_𝒜(s, q′)`: the regular mixture.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_mixture_theory`."""
        w = cls.of_automaton(automaton, factor)
        w.name = f"the regular mixture of {automaton!r}"
        return w._offer("the regular mixture", "of_mixture", automaton, factor)

    @classmethod
    def of_window(cls, cap: int, a: int, b: int, x: float = 1.0, event: Automaton | None = None) -> "Weighting":
        """A window at the caller's odds (VII.52): the node counter of cap
        `𝒥 = cap` (`1 ≤ a ≤ b < 𝒥`), the window's classes accepting at the factor `x^{−k}`, and with an `event`
        automaton its product with the counter, accepting where the event accepts. The factor `x^{−|τ|}` is paid
        node by node, `1/x` at each, so it stays in the range of a double on every window, and a node of more
        than `b` nodes below it has no transition: the run weight is `W(τ) = x^{−|τ|}` on the window (and the
        event) and zero elsewhere. At the pricing of a table's size-tilted reading at `x` the image is the caller's
        table restricted to the window (and the event).

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_window_theory`,
        `PricedGrammars.Book.ChapterVII.regularMixture_prod_windowedNodeCounter_theory`."""
        a, b, cap = (whole_number(v, f"the window's {end}", 1) for v, end in ((a, "a"), (b, "b"), (cap, "cap")))
        if not 1 <= a <= b < cap:
            raise InvalidArgument(f"a window of node sizes is 1 <= a <= b < cap, got a = {a}, b = {b}, cap = {cap}")
        x = float(x)
        if not (0 < x < math.inf and 1.0 / x < math.inf):
            raise InvalidArgument(f"the window's tilt is a double x > 0 whose inverse is one too, got {x!r}")
        if event is not None and not isinstance(event, Automaton):
            raise WrongType(f"a window's event is an Automaton, not {type(event).__name__}")
        counter = NodeCounter(cap)

        automaton = counter if event is None else ProductAutomaton(event, counter)
        listing = _WindowListing(automaton, tuple(automaton.states), b, 1.0 / x)
        accepting = {q: float(automaton.accepts(q) and a <= _size(q) <= b) for q in listing.states}
        w = cls(listing.states, accepting, table=listing.rows,
                name=f"the window [{a}, {b}] at cap {cap}" + ("" if event is None else f" and the event {event!r}"))
        w._read_on, w.automaton = listing, automaton
        return w._offer("the window at the caller's odds", "of_window", cap, a, b, x, event)

    @classmethod
    def of_reach(cls, priced: Any, target: str, budget: int) -> "Weighting":
        """The reach label (VII.D27, VII.48(a)): states `0` (done) and
        `k = 1..K` (pending `k`), start the point mass at `K` (`0` at the target or `K = 0`). At a pending node
        whose rule `R` is not the target, the reach row `P(p|R)/P(reach row of R)` on the productions with a
        child from which the target is reachable, one such child (uniform) pending `k − 1`, the others done; at
        the target and at done, the caller's row with every child done. Several runs per derivation; `Z = 1`;
        `P(τ)·W(τ)` is the reach-label law's mass.

        Lean: `PricedGrammars.Book.ChapterVII.ofReach_productTable_eq_reachTable`,
        `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_reach_theory`."""
        from ..draw import ReachTables

        priced = pricing(priced, "of_reach")
        rt = ReachTables(priced, target, budget)
        g, K = priced.grammar, rt.budget
        states = tuple(range(K + 1))
        start = np.zeros(K + 1)
        start[K if g.start_index != rt.target else 0] = 1.0

        def table(production: Production):
            p = g.production_positions[production.key]
            R = int(g.prod_rule[p])
            r = len(production.refs)
            done = (0,) * r
            yield 0, done, 1.0
            for k in range(1, K + 1):
                if rt.target == R:
                    yield k, done, 1.0
                    continue
                E = rt.eligible[p]
                if not E or not np.isfinite(rt.log_row[R]):
                    continue  # off the reach row (or a rule that does not reach the target): weight zero
                scale = math.exp(-float(rt.log_row[R]))
                for j in E:
                    c = list(done)
                    c[j] = k - 1
                    yield k, tuple(c), scale / len(E)

        w = cls(states, start, table=table, grammar=g, name=f"the reach label at {target!r}, budget {K}")
        return w._offer("the reach-label law", "of_reach", priced, target, budget)

    @classmethod
    def of_annotation(cls, grammar: Grammar, values: Any) -> "Weighting":
        """Forgetting an annotation (VII.3(a)): `values` maps a rule to a count `n`
        (values `1..n`) or a list of values (default: one value); the states are the pairs `(R, j)`, the start
        weight uniform on the values of the start (one value under VII.D5; the run weight is one at every start
        law, so none is taken from the caller), and at a copy `(R, j)` every replica of a production `p` of `R` —
        each reference `S_i` at a value `j_i` of `S_i` — weighs `1/n_p`, `n_p` the number of value tuples of
        `p`. The product table is VII.3(a)'s replica law `P(p|R)/n_p` (ANNOTATE at `Law()`); `W ≡ 1`, `Z = 1`,
        and the image is `P` itself.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_annotation_theory`."""
        from .duplicate import read_values

        sets: dict[str, tuple] = dict.fromkeys(grammar.rules, (None,))
        for R, v in read_values(values, "of_annotation").items():
            grammar.rule_index(R)
            sets[R] = v
        states = tuple((R, j) for R in grammar.rules for j in sets[R])
        s = grammar.start
        start = {(s, j): 1.0 / len(sets[s]) for j in sets[s]}

        def table(production: Production):
            kids = [tuple((S, j) for j in sets[S]) for S in production.refs]
            n_p = math.prod(len(k) for k in kids)
            for j in sets[production.rule]:
                for c in itertools.product(*kids):
                    yield (production.rule, j), c, 1.0 / n_p

        w = cls(states, lambda q: start.get(q, 0.0), table=table, grammar=grammar, name="the annotation's weighting")
        return w._offer("forgetting an annotation", "of_annotation", grammar, values)

    @classmethod
    def of_forced(cls, forced: Any, labels_only: bool = False) -> "Weighting":
        """The decorated skeleton of Laps (V.D20, V.37(a)): the states are the labels —
        `("bit", 0)` and `("bit", 1)` on a node outside every cyclic component (unlabelled, reach-a-component),
        `("count", r)` on a node of a cyclic component (its remaining count) — the start law V.D20's (an entry's
        uniform count on its range; the bit when the switch is on and the start is outside every cyclic
        component). The weight is the row factor (the stay row at a count `r > 0` of an exit rule, the
        component-reaching row under the bit, both divided by `P(p|R)`; one elsewhere) times the label factor
        (the uniform continuation, the fresh counts `U{0..r−1}`, the entries' uniform counts, the bit handed to
        one component-reaching child). The product table is the forced law's rows, `P(τ)·W(τ)` the sum over the
        decorations, `Z = 1` and the image the forced law. With `labels_only=True` the label factor alone (no
        kept set): run weight one on every derivation.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_forced_theory`."""
        from ..sweep.laps.forced import ForcedLaw

        if not isinstance(forced, ForcedLaw):
            raise WrongType(f"of_forced reads a ForcedLaw, not {type(forced).__name__}")
        sk = forced.sk
        L, wid = forced.ranges.L, forced.ranges.w
        top = max((a + b - 1 for a, b in zip(L, wid)), default=0)
        B0, B1 = ("bit", 0), ("bit", 1)
        counts = tuple(("count", r) for r in range(top + 1))
        states = (B0, B1) + counts
        g = sk.grammar

        def entry(S: int) -> list[tuple[Hashable, float]]:
            pos = int(sk.cyc[S])
            return [(("count", r), 1.0 / wid[pos]) for r in range(L[pos], L[pos] + wid[pos])]

        def default(S: int) -> list[tuple[Hashable, float]]:
            return entry(S) if sk.cyc[S] >= 0 else [(B0, 1.0)]

        def assignments(options: list[list[tuple[Hashable, float]]]):
            for combo in itertools.product(*options):
                yield tuple(c for c, _ in combo), math.prod(f for _, f in combo)

        def table(production: Production):
            p = sk.position[production.key]
            R = int(sk.prod_rule[p])
            kids = sk.children[p]
            k = int(sk.cyc[R])
            if k >= 0:
                ins = sk.inside[p]
                for r in range(top + 1):
                    row = 1.0
                    if r > 0 and sk.is_exit_rule[R] and not labels_only:
                        if not sk.stay[p]:
                            continue
                        row = math.exp(float(sk.logPf[p] - sk.logP[p]))
                    if r == 0 or not ins:
                        opts = [[(("count", 0), 1.0)] if i in ins else default(S) for i, S in enumerate(kids)]
                        for c, f in assignments(opts):
                            yield ("count", r), c, row * f
                        continue
                    carry = r - 1 if sk.is_exit_rule[R] else r
                    for j in ins:
                        opts = []
                        for i, S in enumerate(kids):
                            if i == j:
                                opts.append([(("count", carry), 1.0)])
                            elif i in ins:
                                opts.append([(("count", u), 1.0 / r) for u in range(r)])
                            else:
                                opts.append(default(S))
                        for c, f in assignments(opts):
                            yield ("count", r), c, row * f / len(ins)
                return
            opts = [default(S) for S in kids]
            for c, f in assignments(opts):
                yield B0, c, f
            J = sk.reaching_kids[p]
            if not sk.lr[p]:
                if labels_only:
                    for c, f in assignments(opts):
                        yield B1, c, f
                return
            row = 1.0 if labels_only else math.exp(float(sk.logPlr[p] - sk.logP[p]))
            for j in J:
                S = kids[j]
                o = list(opts)
                o[j] = entry(S) if sk.cyc[S] >= 0 else [(B1, 1.0)]  # an entry consumes the bit
                for c, f in assignments(o):
                    yield B1, c, row * f / len(J)

        start = np.zeros(len(states))
        s = sk.start
        if sk.start_cyclic:
            for q, f in entry(s):
                start[states.index(q)] = f
        else:
            start[1 if forced.labelled_start else 0] = 1.0
        name = "the decoration labels" if labels_only else f"the decorated skeleton of {forced!r}"
        w = cls(states, start, table=table, grammar=g, name=name)
        return w._offer("the decoration labels alone" if labels_only else "the forced law", "of_forced", forced, labels_only)

    @classmethod
    def size_tilt(cls, x: float) -> "Weighting":
        """One state with `w ≡ x` (I.37(a)): `W(τ) = x^{|τ|}`, `Z = Z_s(x)`, and below the
        radius of convergence the image is the size tilt's law `P_x`, a pricing of the grammar itself.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_sizeTilt_theory`."""
        x = float(x)
        if not (math.isfinite(x) and x > 0):
            raise InvalidArgument(f"the size tilt is stated at x > 0, got {x!r}")

        def table(production: Production):
            yield 0, (0,) * len(production.refs), x

        return cls((0,), (1.0,), table=table, name=f"the size tilt at x = {x:g}")._offer("the size tilt", "size_tilt", x)

    # -- the run weighting of a synchroniser (VII.43(c)) ------------------------------------------------

    @classmethod
    def of_synchroniser(cls, synchronised: Any, grammar: Grammar | None = None, label_weight: Callable | None = None,
                        start: Any = None) -> "Weighting":
        """The run weighting of a synchronised grammar (VII.D24, VII.43(a), (c)): states the copies'
        states, the weight of production `p` at state `q` with child states `c` the sum of `v(l)` over the
        labels `l` of `p` at the copy `(R_p, q)` that the synchronised grammar keeps and that name `c`, start
        weight one at the start copy's state (at every state a fresh start offers). So `W(τ)` is the sum over the
        runs on `τ` of the products of `v` along them (VII.D31 read through VII.43(a)'s bijection), and
        `product(priced).size_total` is the size-weighted total of `P(p)·v(l)` from the start copy, which
        VII.43(c) bounds by the expected size of `P` wherever the run masses are at most one.

        `synchronised`: a `structure.automaton_product.Synchronised` (from `synchronised_skeleton`; `grammar`, the
        source grammar, is then required) or a CONSTRAIN `Product` (its own source). `label_weight(copy,
        production, label)` is `v` (default `v ≡ 1`: the state synchroniser at CONSTRAIN's kept set and at the
        depth masks, whose runs are unique, VII.43(c)); for the product synchroniser `v = P₂(p₂|R₂)`, the label
        being `(p₂, σ)`. `start`: a state to start from instead. A reading: the drawer does not draw it (VII.56(d)).

        Lean: `PricedGrammars.Book.ChapterVII.sizeTotal_carry_mul_door`,
        `PricedGrammars.Book.ChapterVII.tsum_synced_chart_prob_le_one`,
        `PricedGrammars.Book.ChapterVII.transitionMask_runMass_le_one`,
        `PricedGrammars.Book.ChapterVII.depthMask_runMass_le_one`,
        `PricedGrammars.Book.ChapterVII.fullMask_runMass_le_one`."""
        copy_of = getattr(synchronised, "copy_of", None)
        if copy_of is None:
            copy_of = getattr(synchronised, "rule_state", None)
        if copy_of is None or not hasattr(synchronised, "origin"):
            raise WrongType("of_synchroniser reads a synchronised grammar (`Synchronised` or a CONSTRAIN `Product`)")
        source = getattr(synchronised, "source", None) or grammar
        if not isinstance(source, Grammar):
            raise InvalidArgument("of_synchroniser: the source grammar is needed (pass grammar=)")
        built: Grammar = synchronised.grammar
        labels = getattr(synchronised, "label", {}) or {}
        states = tuple(dict.fromkeys(q for _, q in copy_of.values()))
        rows: dict[int, list[tuple[Hashable, tuple, float]]] = {}
        for prod in built.productions:
            pos = synchronised.origin.get(prod.key)
            if pos is None:
                continue  # a fresh start production
            copy = copy_of[prod.rule]
            kids = tuple(copy_of[ref][1] for ref in prod.refs)
            v = 1.0 if label_weight is None else float(label_weight(copy, source.productions[pos], labels.get(prod.key)))
            rows.setdefault(int(pos), []).append((copy[1], kids, v))
        if start is not None:
            if start not in states:
                raise InvalidArgument(f"of_synchroniser: no copy at the state {start!r}")
            begin = {start: 1.0}
        else:
            fresh = getattr(synchronised, "start_copy", None) or {}
            offered = list(fresh.values()) if fresh else []
            if not offered and getattr(synchronised, "start_state", None):
                offered = [(source.start, q) for q in synchronised.start_state.values()]
            if not offered:
                offered = [copy_of[built.start]]
            begin = {q: 1.0 for _, q in offered}
        positions = source.production_positions

        def table(production: Production):
            return rows.get(positions[production.key], ())

        w = cls(states, begin, table=table, grammar=source,
                name=f"the run weighting of a synchronised grammar ({len(copy_of)} copies)")
        w.reading = "the run mass of a synchroniser (VII.43(c)): a reading, not drawn"
        w._made = "of_synchroniser", (synchronised, grammar, label_weight, start), {}
        return w
