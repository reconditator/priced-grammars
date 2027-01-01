"""The top-down window drawer: a fold automaton's conditional law drawn node by node, no product built.

The window drawer of the drawing layer (`draw.Window`) draws the caller's law given that a constraint
automaton accepts (VII.25(d)), here for the two windows of VII.D27 (`ProductionCounter`, `HeightWindow`):
the conditional law is the draw law of the conditional rows `P(p|R) Π_i P_𝒜(S_i, c_i) / P_𝒜(R, q)` at
`(R, q) → (p, c)` on the rooted labelled copy with the automaton's states as labels, below the start law
`π(q) ∝ P_𝒜(s, q)` over the accepting states (VII.46(c), the book's theorem `PricedGrammars.Book.ChapterVII.treeAutomaton_conditional_drawLaw_theory`;
`PricedGrammars.Skeleton.TreeAutomaton.conditional_drawLaw_theory`). The rejection form
(VII.29; `constrain.rejection_sampler`) draws the same law from the base.

**Tables per automaton** (`FoldTables`, the analogue of the stage draw's class tables,
`sweep/topdown.py`): the state masses `P_𝒜(R, q)` (the probability that a derivation from `R` evaluates
to `q`), the least solution of the tree system (`state_masses.StateSystem`); per production and reference `j` the
*suffix table*, the law of the fold of the child states `j, j+1, …` under the state masses. Every table is held in
logarithms. A transition
reads the child states only through the automaton's fold (`FoldAutomaton`), so a row of the labelled copy
— up to `|𝒬|^r` copies of a production — is never listed: a draw at `(R, q)` chooses the production by
`P(p|R) Σ_{f: finish(p, f) = q} C_p(f)`, then the fold value `f`, then each child's state given the fold
still owed, reference by reference (the marginals of the conditional row, as the stage draw reads its classes). The
door share vector (CONSTRAIN's `Law()` shares on the product) is not formed here and not offered;
`Drawer.oracle()` has it, for checking.

## Implements
VII.D27 (the windows' conditional laws), VII.D28 and VII.50 (the regular mixture: the start law
`π(q) ∝ w(q) P_𝒜(s, q)` over the accepting states, the same conditional rows below; the coverage
automaton of VII.49 is a fold automaton and is drawn here too), VII.48(b) (the conditional law given
a window is the draw law of the automaton's conditional table; its cost `−ln P(window)`, VII.47, read
off `acceptance`), VII.25(d) (the conditional rows), VII.46(c).

## Scope
The state masses are solved in logarithms, each with a certified bracket: a rare state keeps its digits however small
its mass and however long the routes to it. A law within about `2e-8` of critical is refused (`Undecided`). The fold
tables are dense in the fold values: `O(Σ_p r_p · |F|)` floats, and the system has `O(Σ_p r_p · |𝒬| · |F|)`
terms, small for the windows (`|F| = 𝒥 + 1`, `b + 2`). Only fold automata
are drawn top-down; any other automaton is drawn by rejection. For a regular mixture by rejection over any
automaton, `StateMasses` gives the state masses `P_𝒜(R, q)` without a fold: the least solution on CONSTRAIN's
product with every state offered (its size limits apply), no top-down draw.
"""

from __future__ import annotations

from collections.abc import Hashable
from typing import Any

import numpy as np

from ..derivation import Derivation, assemble
from ..draw import pricing_rows
from ..draw_conditioning import MAX_MEMORY, memory_limit, require_fold_room
from ..errors import InvalidArgument, Refused, WrongType
from ..systems import log_least_solution, log_row_sum
from .automaton import Automaton, FoldAutomaton
from .policy import pricing
from .state_masses import StateSystem, choose


class _Readings:
    """What the tables of an automaton say of the start: `log_beta[R, q] = ln P_𝒜(R, q)` read at the start rule."""

    grammar: Any
    automaton: Any
    accepting: np.ndarray
    log_beta: np.ndarray

    @property
    def beta(self) -> np.ndarray:
        """`P_𝒜(R, q)`, rules by states (zero where the mass is below the smallest double; `log_beta` has it)."""
        with np.errstate(under="ignore"):
            return np.exp(self.log_beta)

    def log_acceptance(self) -> float:
        """`ln P(accepted)`, `−∞` when no derivation is accepted."""
        log = np.logaddexp.reduce(self.log_beta[self.grammar.start_index][self.accepting], initial=-np.inf)
        return min(float(log), 0.0)  # a probability: rounding capped at one

    def acceptance(self) -> float:
        """`P(accepted) = Σ_{q ∈ F} P_𝒜(s, q)`; the cost of the condition (VII.47) is `−log_acceptance()`."""
        return float(np.exp(self.log_acceptance()))

    def _log_start(self, factor: Any) -> np.ndarray:
        """`ln (w(q) P_𝒜(s, q))` on the accepting states, `−∞` elsewhere. Refused when it has no mass."""
        with np.errstate(divide="ignore"):
            log_w = np.log(np.ones(len(self.accepting)) if factor is None else _factor(factor, len(self.accepting)))
        log = np.where(self.accepting, self.log_beta[self.grammar.start_index] + log_w, -np.inf)
        if not np.any(log > -np.inf):
            raise Refused(f"{self.automaton!r}: no derivation is accepted at a positive weight")
        return log

    def start_law(self, factor: np.ndarray | None = None) -> np.ndarray:
        """The start law over the states (in `states` order): `π(q) ∝ w(q) P_𝒜(s, q)` on the accepting
        states (VII.D28's regular mixture; `w ≡ 1`, the default, is the conditional law given acceptance),
        zero elsewhere. Refused when it has no mass."""
        log = self._log_start(factor)
        with np.errstate(under="ignore"):
            law = np.exp(log - log.max())
        return law / law.sum()


def _factor(factor: Any, size: int) -> np.ndarray:
    w = np.asarray(factor, dtype=float)
    if w.shape != (size,) or not np.all((w >= 0) & np.isfinite(w)):
        raise InvalidArgument(f"the factor is {size} finite numbers >= 0, one per state, got {factor!r}")
    return w


class FoldTables(_Readings):
    """`FoldTables(priced, automaton, max_memory=4 * 2**30)`: the state masses and suffix tables of a fold automaton under
    `priced`'s law, and the top-down draw of the conditional law given acceptance. `log_beta[R, q]` is
    `ln P_𝒜(R, q)` and `log_suffix[p][j][f]` the log of the mass of the fold value `f` of the references
    `j, j + 1, …` of `p`; `beta` and `suffix` are their exponentials. Tables that need more than `max_memory` bytes by
    their estimate are refused before anything is tabulated (None: no limit)."""

    def __init__(self, priced: Any, automaton: FoldAutomaton, max_memory: float | None = MAX_MEMORY):
        if not isinstance(automaton, FoldAutomaton):
            raise WrongType(f"the top-down window drawer reads a FoldAutomaton, not {type(automaton).__name__}")
        priced = pricing(priced, type(self).__name__)
        g = priced.grammar
        automaton._check_names(g)
        require_fold_room(g, automaton, memory_limit(max_memory))
        self.priced, self.grammar, self.automaton = priced, g, automaton
        rows = pricing_rows(priced)  # the drawing layer's one read of the pricing output
        self.P, self.log_P = rows.array, rows.log
        self.states: tuple[Hashable, ...] = tuple(automaton.states)
        self.folds: tuple[Hashable, ...] = tuple(automaton.folds)
        state_at = {q: i for i, q in enumerate(self.states)}
        fold_at = {f: i for i, f in enumerate(self.folds)}
        self.unit = fold_at[automaton.unit]
        # joined[c, f']: the fold of a child state c in front of the rest's fold f'
        embedded = [automaton.embed(q) for q in self.states]
        self.joined = np.array([[fold_at[automaton.combine(e, f)] for f in self.folds] for e in embedded], dtype=np.int64)
        # _pairs[f]: the flat places of `joined` that hold f, the pairs (c, f') a child's draw chooses among
        order = np.argsort(self.joined.ravel(), kind="stable")
        self._pairs = np.split(order, np.searchsorted(self.joined.ravel()[order], np.arange(1, len(self.folds))))
        self.children = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
        # finish[p, f]: the state at a node of p whose children fold to f
        self.finish = np.array([[state_at[automaton.finish(p, f)] for f in self.folds] for p in g.productions],
                               dtype=np.int64).reshape(len(g.productions), len(self.folds))
        self.prods = [np.flatnonzero(g.prod_rule == R) for R in range(len(g.rules))]
        self.accepting = np.array([bool(automaton.accepts(q)) for q in self.states])
        self.log_beta = self._state_masses()
        self.log_suffix = [self._suffixes(p) for p in range(len(g.productions))]

    @property
    def suffix(self) -> list[list[np.ndarray]]:
        """The suffix tables themselves, `exp` of `log_suffix`."""
        with np.errstate(under="ignore"):
            return [[np.exp(t) for t in tables] for tables in self.log_suffix]

    def _state_masses(self) -> np.ndarray:
        """`ln P_𝒜(R, q)`: the least solution of the tree system, one unknown per `(R, q)` and one per fold value of
        the references `j, j + 1, …` (`1 ≤ j ≤ r − 2`), shared by the productions that end in the same references."""
        nq, nf = len(self.states), len(self.folds)
        system = StateSystem()
        mass = system.unknowns(len(self.grammar.rules) * nq).reshape(-1, nq)
        tails: dict[tuple[int, ...], tuple[np.ndarray, np.ndarray]] = {}

        def fronted(kids: list[int]) -> tuple[np.ndarray, tuple[np.ndarray, np.ndarray]]:
            """Per state of `kids[0]` and value of the rest: the fold, and the two unknowns."""
            folds, unknowns = tail(kids[1:])
            c, k = (a.ravel() for a in np.indices((nq, len(folds))))
            return self.joined[c, folds[k]], (mass[kids[0]][c], unknowns[k])

        def tail(kids: list[int]) -> tuple[np.ndarray, np.ndarray]:
            """The values the fold of `kids` can take and the unknown holding each one's mass."""
            if len(kids) == 1:
                return self.joined[:, self.unit], mass[kids[0]]
            key = tuple(kids)
            if key not in tails:
                fold, factors = fronted(kids)
                unknowns = system.unknowns(nf)
                system.add(unknowns[fold], 0.0, *factors)
                tails[key] = np.arange(nf), unknowns
            return tails[key]

        for p, R in enumerate(self.grammar.prod_rule):
            kids = self.children[p]
            if not kids:
                fold, factors = np.array([self.unit]), ()
            elif len(kids) == 1:
                fold, factors = self.joined[:, self.unit], (mass[kids[0]],)
            else:
                for j in range(len(kids) - 2, 0, -1):  # the shortest tail first
                    tail(kids[j:])
                fold, factors = fronted(kids)
            system.add(mass[R][self.finish[p][fold]], self.log_P[p], *factors)
        return system.solve().log[mass]

    def _suffixes(self, p: int) -> list[np.ndarray]:
        """The log laws of the folds of the references `j, j+1, …` of `p`, `j = 0..r` (at `r`: the unit)."""
        last = np.full(len(self.folds), -np.inf)
        last[self.unit] = 0.0
        out = [last]
        for S in reversed(self.children[p]):
            joint = self.log_beta[S][:, None] + out[-1][None, :]
            out.append(log_row_sum(joint.ravel(), self.joined.ravel(), len(self.folds)))
        out.reverse()
        return out

    def draw(self, rng: np.random.Generator, factor: np.ndarray | None = None,
             labels: list | None = None) -> Derivation:
        """One derivation of the caller's grammar under the regular mixture at `factor` (per state, in
        `states` order; None: the conditional law given acceptance). With a list `labels`, each node's
        state (the label of its copy) is appended in preorder."""
        sequence: list[int] = []
        stack = [(self.grammar.start_index, choose(self._log_start(factor), rng))]  # the root's state from the start law
        while stack:
            R, q = stack.pop()
            p, kids = self._node(R, q, rng)
            sequence.append(p)
            if labels is not None:
                labels.append(self.states[q])
            stack.extend(reversed(list(zip(self.children[p], kids))))
        return assemble(self.grammar.productions, sequence)

    def _node(self, R: int, q: int, rng: np.random.Generator) -> tuple[int, list[int]]:
        """The copy drawn at `(R, q)`: the production, its fold value, then each child's state given the
        fold the remaining references owe (the conditional row's marginals; no row is listed)."""
        prods = self.prods[R]
        owed = [np.where(self.finish[p] == q, self.log_suffix[p][0], -np.inf) for p in prods]
        i = choose([self.log_P[p] + np.logaddexp.reduce(t) for p, t in zip(prods, owed)], rng)
        p = int(prods[i])
        f = choose(owed[i], rng)
        kids = []
        for j, S in enumerate(self.children[p]):
            # (c, f'): the child's state c and the rest's fold f', with combine(embed c, f') = f
            c, rest = np.divmod(self._pairs[f], len(self.folds))
            k = choose(self.log_beta[S][c] + self.log_suffix[p][j + 1][rest], rng)
            kids.append(int(c[k]))
            f = int(rest[k])
        return p, kids


class StateMasses(_Readings):
    """`StateMasses(priced, automaton)`: the state masses `P_𝒜(R, q)` of ANY constraint automaton under
    `priced`'s law, with `FoldTables`' readers but no top-down draw: what the regular mixture drawn by
    rejection reads (`draw.Mixture(..., method="rejection")`, VII.50(b): its start law, normaliser and
    density). The masses are the least solution of the tree system on CONSTRAIN's product with every state
    offered at the start (`structure.constrain`, VII.25(d); its size limits apply): `P_𝒜(R, q)` is the
    probability of the product rule `(R, q)`'s kept derivations, zero where the product has no such rule.
    Refused, as CONSTRAIN is, when no state is attainable from the start."""

    def __init__(self, priced: Any, automaton: Any):
        from .constrain import Constrain, log_base_rows

        if not isinstance(automaton, Automaton):
            raise WrongType(f"state masses read a structure.Automaton, not {type(automaton).__name__}")
        priced = pricing(priced, type(self).__name__)
        g = priced.grammar
        self.priced, self.grammar, self.automaton = priced, g, automaton
        self.states: tuple[Hashable, ...] = tuple(automaton.states)
        state_at = {q: i for i, q in enumerate(self.states)}
        skeleton = Constrain(_EveryState(automaton)).skeleton(g)
        log_mass = log_least_solution(skeleton.grammar, log_base_rows(priced, skeleton))
        product, pg = skeleton.record.product, skeleton.grammar
        self.log_beta = np.full((len(g.rules), len(self.states)), -np.inf)
        for name, (rule, q) in product.rule_state.items():
            if name in pg.rule_positions:
                self.log_beta[g.rule_positions[rule], state_at[q]] = log_mass[pg.rule_positions[name]]
        self.accepting = np.array([bool(automaton.accepts(q)) for q in self.states])


class _EveryState(Automaton):
    """`automaton` with every state accepting (so CONSTRAIN offers every attainable state at the start)."""

    def __init__(self, automaton: Automaton):
        self.automaton = automaton

    @property
    def states(self) -> Any:
        return self.automaton.states

    def step(self, production: Any, child_states: Any) -> Hashable:
        return self.automaton.step(production, child_states)

    def _check_names(self, grammar: Any) -> None:
        self.automaton._check_names(grammar)

    def _fold(self, production: Any) -> Any:
        return self.automaton._fold(production)

    def accepts(self, state: Hashable) -> bool:
        return True

    def label(self, state: Hashable) -> str:
        return self.automaton.label(state)

    def __repr__(self) -> str:
        return f"every state of {self.automaton!r}"
