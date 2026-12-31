"""THE FINITE-MACHINE WEIGHTING (VII.D31) and its forgotten image (VII.56): one reading of the drawing layer.

A *finite-machine weighting* of a grammar is a finite set of states `Q`, a start weight `α ≥ 0` on `Q` and a
weight `w(q, p, c) ≥ 0` for every state `q`, production `p` and assignment `c` of a state to each reference of
`p`'s body (`Weighting`). A *run* on a derivation `τ` puts a state on every node; the *run weight* `W(τ)` is the
sum over the runs of `α(root state)` times the product of the weights along the run (`Weighting.run_weight`, by
dynamic programming over the nodes, children first: never a list of runs).

**The product** (`Weighting.product(priced)`, a `WeightingProduct`; VII.56(a)). The rooted labelled copy of the
grammar with the states as labels carries the weight table `ω(q, p, c) = P(p|R)·w(q, p, c)`, the pricing
output `P` read once (`draw.pricing_rows`), with `α` as the root's row. Its *copy totals* `Z_q(R)` (the tree
total of `ω` from the copy `(R, q)`) are the certified least solution of the tree system on the copies
(`systems.certified_least_solution`: finite values bracketed, infinite ones certified by a growth vector,
zero ones read off the support exactly), and the total is `Z = Σ_q α(q)·Z_q(s) = Σ_τ P(τ)·W(τ)`. The named
law of the table has the start law `α(q)·Z_q(s)/Z` at the root and the rows `ω(e)·Π Z(children)/Z(copy)`
below; its *trim part* is the live part of those rows — the copies they reach from the root. A copy of
total zero is never reached, nor a copy of infinite total beside a dead sibling; at `Z = ∞` the start law
vanishes and the trim part is not formed. `Z = 0` is the refusal (the root is not generating through
positive weight), read off the support with no rounding.

**The image** (VII.56(b)). When `Z > 0` and the size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` is finite, the law
`τ ↦ P(τ)·W(τ)/Z` is the draw law of that weight table on the labelled copy: the named law on the trim part is
proper, strictly positive and subcritical, and forgetting the labels gives `P·W/Z`, the runs summed over. The
size-weighted total is `Z·Σ_q π(q)·e(s, q)`, `e` the named law's expected sizes on the trim part, checked by
`linear.certified_expected_size` (a Collatz–Wielandt vector checked under outward rounding). The drawing layer draws that law top-down over
the trim part (`Drawer(pricing, weighting)`, kind "machine"; VII.D26): a start state by the start law, then at
each copy a transition by its named row — a reading of the table, nothing installed, no pricing formed. The
density against `P` is `W(τ)/Z` (VII.56(c), VII.51(a)). The door share vector of the trim part (VII.56(b)'s
"exactly one door share vector") is a theorem's object, read only by `oracle()`, for checking.

**The instances** (VII.56(c)), each reproducing a draw law the program already offers:
`of_automaton` (CONSTRAIN's conditional law, the 0/1 deterministic case, `Z = P(A)`), `of_coverage` (VII.49),
`of_counter` (the saturated production counter at a class factor, V.30(c), VII.46(a)), `of_quota` (VII.48(c)),
`of_mixture` (the factor on accepting states, VII.50), `of_window` (a window at the caller's odds, VII.52, with
an optional event automaton), `of_reach` (the reach label, VII.48(a), nondeterministic, `Z = 1`), `of_forced`
(the decorated skeleton of Laps, V.37(a), `Z = 1`; `labels_only=True` the decoration labels alone, run weight
one), `of_annotation` (forgetting an annotation, VII.3(a), `W ≡ 1`) and `size_tilt` (one state, `w ≡ x`, I.37(a)).

**Scope of the operation (VII.56(d)).** VII.56 is a reading of the labelled-copy door, not an operation: the
program offers its draw laws one by one, and a weighting it does not offer (a depth counter whose weight is
the ratio of two pricings, say) is covered by the theorem and still refused by
the program. So the drawer draws only the weightings the instances above build (`Weighting.offered`); a
caller's own `Weighting` is a reading — its run weight, product table, totals, trim part and image masses —
and `Drawer` refuses to draw it (probabilities are output only: nothing steers the generator by a weight the program does
not offer).

## Implements
VII.D31 (the weighting, its runs and run weight; the 0/1 automaton case, the one-run counters, the
nondeterministic reach label); VII.56(a) (the product table, the root row, `Z`, the trim part and its
agreement with the raw table's live part), (b) (the image, the refusal at `Z = 0`, the totals on the trim part;
witnesses C, N, U, S in the tests), (c) (the instances, the density reading, the run-mass bound of VII.43(c):
`W ≤ 1` keeps the size-weighted total below `P`'s expected size). The run weighting of a synchronised grammar
(`of_synchroniser`, VII.43(a), (c)): the run masses of the state synchroniser (CONSTRAIN, the depth masks) and of the
product synchroniser at `v = P₂`, and the size bound they give.

## Scope
The copy totals are certified where the floats can tell (`systems`); a tree system within rounding of critical
(witness C: `Z = 3/2` is a double root) is solved in floats by Newton's method from zero, the totals are then
marked uncertified (`WeightingProduct.certified`, `.undecided`), and the drawer refuses (the size-weighted total
cannot be certified finite there; at witness C it is infinite). The product lists, for every production and
state, the child-state assignments of positive weight (`Weighting.transitions`): up to `|Q|^r` per production of
`r` references, so the product is for machines of modest size, and one past `max_memory` bytes by the estimate
`TRANSITION_BYTES` is refused before it is built. A window lists the states some derivation attains, and of those the
choices that leave the node within the window; every other machine lists its whole table. Run weights are floats in log
scale per node.
"""

from __future__ import annotations

import math
from collections import deque
from collections.abc import Callable, Hashable
from typing import Any

import numpy as np
import scipy.sparse as sp

from .. import graph
from ..derivation import Derivation, assemble
from ..draw import log_probability, pricing_rows
from ..draw_conditioning import MAX_MEMORY, memory_limit
from ..errors import InvalidArgument, Refused, SolveFailed, Undecided, WrongType
from ..grammar import Grammar, Ref
from ..linear import blocks, certified_expected_size, mean_matrix
from ..systems import certified_least_solution
from .automaton import close_under
from .policy import pricing
from .weighting_machine import Weighting, _logsumexp, from_log

__all__ = ["Weighting", "WeightingProduct"]

ROOT = "⊤"  # the fresh root of the rooted labelled copy; no copy name can equal it (copies end in `#k`)
NEWTON_STEPS = 400  # the float fallback's Newton steps from zero (implementation choice)
TRANSITION_BYTES = 2048  # measured peak per transition while a product is built and solved, rounded up


class WeightingProduct:
    """`WeightingProduct(priced, weighting, max_memory=4 GiB)` (`Weighting.product`): the labelled-copy table `P·w` with `α` at the
    root (VII.56(a)), its copy totals, total, start law, trim part and image.

    Copies are indexed `R·|Q| + q`. `log_totals[R, q] = ln Z_q(R)` (`+inf` infinite, `-inf` zero), with
    `log_totals_upper` / `log_totals_lower` its certified bracket; `log_total = ln Z`, and `log_total_bracket` its bracket,
    the certified ends of the start copies summed and rounded outward;
    `certified` False (and `undecided` the reason) when the floats could not certify the totals (then the
    values are a float Newton solve). `refused` is `Z = 0` (VII.56(b)), read off the support exactly.
    `start_law[q] = α(q)·Z_q(s)/Z` (zero at `Z ∈ {0, ∞}`); `trim` the copies of the trim part (a sorted
    tuple of `(rule, state)`), `raw_reach` the copies the raw table reaches from the root through positive
    weight."""

    def __init__(self, priced: Any, weighting: Weighting, max_memory: float | None = MAX_MEMORY):
        priced = pricing(priced, "a weighting's product")
        if not isinstance(weighting, Weighting):
            raise WrongType(f"a product of a PricedGrammar and a Weighting, not {type(weighting).__name__}")
        g = priced.grammar
        if weighting.grammar is not None and weighting.grammar != g:
            raise InvalidArgument(f"{weighting.name} reads another grammar than the pricing's")
        if weighting.automaton is not None:
            weighting.automaton._check_names(g)
        max_memory = memory_limit(max_memory)
        rows = self._listed(g, weighting, math.inf if max_memory is None else max_memory / TRANSITION_BYTES)
        self.priced, self.weighting, self.grammar = priced, weighting, g
        nQ, nR = len(weighting.states), len(g.rules)
        self.n_states, self.n_copies = nQ, nQ * nR
        logP = pricing_rows(priced).log  # the drawing layer's one read of the pricing output
        e_copy, e_prod, e_kids, e_logw = [], [], [], []
        for p, prod in enumerate(g.productions):
            if not np.isfinite(logP[p]):
                continue
            R = int(g.prod_rule[p])
            kids = [g.rule_positions[S] for S in prod.refs]
            for qi, c, w in rows(p):
                e_copy.append(R * nQ + qi)
                e_prod.append(p)
                e_kids.append(tuple(S * nQ + ci for S, ci in zip(kids, c)))
                e_logw.append(float(logP[p]) + math.log(w))
        self.e_copy = np.array(e_copy, dtype=np.int64)
        self.e_prod = np.array(e_prod, dtype=np.int64)
        self.e_kids = e_kids
        self.e_logw = np.array(e_logw, dtype=float)
        n_e = len(e_copy)
        self.by_copy: list[list[int]] = [[] for _ in range(self.n_copies)]
        for e, y in enumerate(e_copy):
            self.by_copy[y].append(e)
        self.log_alpha = np.log(np.where(weighting.start_weight > 0, weighting.start_weight, 1.0))
        self.log_alpha[weighting.start_weight <= 0] = -np.inf
        s = g.start_index
        self.root_copies = s * nQ + np.arange(nQ)
        # the support's productivity: a copy of total zero has no derivation of positive weight (exact)
        rows, cols = [], []
        for e, kids in enumerate(e_kids):
            for y in kids:
                rows.append(e)
                cols.append(y)
        C = sp.csr_matrix((np.ones(len(rows)), (np.array(rows, dtype=np.int64), np.array(cols, dtype=np.int64))),
                          shape=(n_e, self.n_copies))
        C.sum_duplicates()
        depth, _ = graph.productivity(C, self.e_copy, self.n_copies)
        self.productive = depth >= 0
        self.refused = not bool(np.any((weighting.start_weight > 0) & self.productive[self.root_copies]))
        self.raw_reach = self._reach(weighting.start_weight > 0, lambda e: True)
        self._solve()
        Zs = self.log_totals.ravel()[self.root_copies]
        on = weighting.start_weight > 0  # the root's productions: a state of zero start weight adds nothing
        la = self.log_alpha[on]
        self.log_total = _logsumexp(la + Zs[on])
        up = _logsumexp(la + self.log_totals_upper.ravel()[self.root_copies][on])
        lo = _logsumexp(la + self.log_totals_lower.ravel()[self.root_copies][on])
        finite = np.concatenate([a[np.isfinite(a)] for a in (la, self.log_totals_upper.ravel()[self.root_copies][on],
                                                             self.log_totals_lower.ravel()[self.root_copies][on])])
        # the sum in logarithms, rounded outward: a rounding error per term and per unit of the logarithms added
        slack = np.finfo(float).eps * (len(la) + 8 + 4 * float(np.abs(finite).max(initial=0.0)))
        self.log_total_bracket = (lo - slack, up + slack)
        if self.refused:
            self.log_total, self.log_total_bracket = -np.inf, (-np.inf, -np.inf)
        if np.isfinite(self.log_total):
            self.start_law = np.zeros(nQ)
            self.start_law[on] = np.exp(self.log_alpha[on] + Zs[on] - self.log_total)
        else:
            self.start_law = np.zeros(nQ)  # Z ∈ {0, ∞}: the junk start law, the trim part is not formed
        flat = self.log_totals.ravel()
        live = np.isfinite(flat)  # 0 < Z < ∞ (zero copies are -inf)
        with np.errstate(invalid="ignore"):
            self.log_rows = np.array([self.e_logw[e] + sum(flat[y] for y in self.e_kids[e]) - flat[self.e_copy[e]]
                                      if all(live[y] for y in self.e_kids[e]) and live[self.e_copy[e]] else -np.inf
                                      for e in range(n_e)], dtype=float)
        self.trim_mask = self._reach(self.start_law > 0, lambda e: self.log_rows[e] > -np.inf)
        self._draw_tables: dict[int, tuple[np.ndarray, np.ndarray]] | None = None
        self._size: tuple | None = None

    # -- construction -----------------------------------------------------------------------------------

    @staticmethod
    def _listed(g: Grammar, weighting: Weighting, most: float) -> Callable[[int], Any]:
        """What lists the transitions of each production, by its position: `Refused` before the first where their
        number is known and past `most`, else as soon as it passes it."""
        listing, among, left = weighting._read_on, [None] * len(g.productions), [most]

        def check(so_far: str = "") -> None:
            total = sum(listing.count(p, pools) for p, pools in zip(g.productions, among))
            if total > most:
                raise Refused(f"{weighting.name} on this grammar lists {total} transitions{so_far}, about "
                              f"{total * TRANSITION_BYTES / 2**30:.3g} GiB to build and solve (limit "
                              f"{most * TRANSITION_BYTES / 2**30:.3g} GiB): narrow it, or raise max_memory")

        if listing is not None and listing.attained_only:
            attained: dict[str, list[Hashable]] = {R: [] for R in g.rules}
            among = [[attained[S] for S in p.refs] for p in g.productions]
            checked = [most]

            def room(tuples: int, _: int) -> None:  # the search for the states can be long: it ends where they are too many
                if tuples > 2 * checked[0]:
                    checked[0] = tuples
                    check(" or more")

            close_under([(p, p.rule, p.refs) for p in g.productions], listing.automaton, attained, room)
        if listing is not None:
            check()

        def rows(p: int) -> Any:
            out = weighting.transitions(g.productions[p], among[p], left[0])
            left[0] -= len(out)
            return out

        return rows

    def _reach(self, start: np.ndarray, kept) -> np.ndarray:
        """The copies reached from the root (start states `start`) through the entries `kept` accepts."""
        seen = np.zeros(self.n_copies, dtype=bool)
        queue = deque(int(y) for y in self.root_copies[np.asarray(start, dtype=bool)])
        for y in queue:
            seen[y] = True
        while queue:
            y = queue.popleft()
            for e in self.by_copy[y]:
                if kept(e):
                    for z in self.e_kids[e]:
                        if not seen[z]:
                            seen[z] = True
                            queue.append(z)
        return seen

    def copy_name(self, y: int) -> str:
        """The name `rule#state` of the copy with index `y`."""
        return f"{self.grammar.rules[y // self.n_states]}#{y % self.n_states}"

    def _support_grammar(self) -> tuple[Grammar, list, np.ndarray]:
        """The support of the product table as a grammar: the productive copies, the entries with every child
        productive, and a fresh root with one production per productive copy (so every copy is solved)."""
        live = self.productive
        rules: dict[str, list] = {ROOT: []}
        origin: list[int | None] = []
        logw: list[float] = []
        copies = np.flatnonzero(live)
        for y in copies:
            rules[ROOT].append([Ref(self.copy_name(int(y)))])
            origin.append(None)
            logw.append(0.0)
        for y in copies:
            alts = rules.setdefault(self.copy_name(int(y)), [])
            for e in self.by_copy[int(y)]:
                if all(live[z] for z in self.e_kids[e]):
                    alts.append(self._body(e))
                    origin.append(e)
                    logw.append(float(self.e_logw[e]))
        grammar = Grammar(rules, start=ROOT)  # rule by rule in insertion order: the order of `origin`
        if len(grammar.productions) != len(origin):
            raise SolveFailed("the support of the product table lost a production: internal inconsistency")
        return grammar, origin, np.array(logw, dtype=float)

    def _body(self, e: int) -> list:
        """The body of entry `e`: the production's tokens, each reference to its child's copy."""
        prod = self.grammar.productions[int(self.e_prod[e])]
        kids = iter(self.e_kids[e])
        body = [Ref(self.copy_name(next(kids))) if isinstance(sym, Ref) else sym for sym in prod.body]
        return (body, {"cost": prod.cost})

    def _solve(self) -> None:
        """The copy totals: the certified least solution on the support (zero off it, exactly)."""
        nR, nQ = len(self.grammar.rules), self.n_states
        L = np.full(self.n_copies, -np.inf)
        U, D = L.copy(), L.copy()
        self.certified, self.undecided = True, None
        if self.productive.any():
            sup, origin, logw = self._support_grammar()
            try:
                sol = certified_least_solution(sup, logw)
                vals, ups, dns = sol.log, sol.upper, sol.lower
            except Undecided as err:
                self.certified, self.undecided = False, str(err)
                vals = _float_least_solution(sup, logw)
                ups = np.full(len(vals), np.inf)
                dns = np.full(len(vals), -np.inf)
            for k, name in enumerate(sup.rules):
                if name == ROOT:
                    continue
                y = self._copy_of(name)
                L[y], U[y], D[y] = vals[k], ups[k], dns[k]
        self.log_totals = L.reshape(nR, nQ)
        self.log_totals_upper = U.reshape(nR, nQ)
        self.log_totals_lower = D.reshape(nR, nQ)

    def _copy_of(self, name: str) -> int:
        rule, k = name.rsplit("#", 1)
        return self.grammar.rule_positions[rule] * self.n_states + int(k)

    # -- readings ---------------------------------------------------------------------------------------

    @property
    def total(self) -> float:
        """`Z = Σ_q α(q)·Z_q(s) = Σ_τ P(τ)·W(τ)` (VII.56(a)). Refused past the largest double, where
        `log_total` has it.

        Lean: `PricedGrammars.Book.ChapterVII.rootedProductTable_root_eq_startLaw`."""
        return from_log(self.log_total, f"{self.weighting.name}: the total", "log_total")

    def copy_total(self, rule: str, state: Hashable) -> float:
        """`Z_q(R)`, the tree total of the table from the copy `(R, q)`."""
        return from_log(float(self.log_totals[self.grammar.rule_index(rule), self.weighting.index[state]]),
                        f"{self.weighting.name}: the copy total", "log_totals")

    def table(self, rule: str, state: Hashable) -> list[tuple[tuple[str, int], tuple, float]]:
        """The row of the copy `(R, q)` in the product table: `(production key, child states, P(p|R)·w)` for
        every transition of positive weight (VII.56(a))."""
        y = self.grammar.rule_index(rule) * self.n_states + self.weighting.index[state]
        st = self.weighting.states
        return [(self.grammar.productions[int(self.e_prod[e])].key,
                 tuple(st[z % self.n_states] for z in self.e_kids[e]), float(np.exp(self.e_logw[e])))
                for e in self.by_copy[y]]

    def named_rows(self, rule: str, state: Hashable) -> list[tuple[tuple[str, int], tuple, float]]:
        """The named law's row at `(R, q)`: `P(p|R)·w·Π Z(children) / Z_q(R)` per transition (zero where a child
        total is zero or infinite)."""
        y = self.grammar.rule_index(rule) * self.n_states + self.weighting.index[state]
        st = self.weighting.states
        return [(self.grammar.productions[int(self.e_prod[e])].key,
                 tuple(st[z % self.n_states] for z in self.e_kids[e]), float(np.exp(self.log_rows[e])))
                for e in self.by_copy[y]]

    @property
    def trim(self) -> tuple[tuple[str, Hashable], ...]:
        """The copies of the trim part (VII.56(a)): those the named law's rows reach from the root."""
        return self._named(self.trim_mask)

    @property
    def raw_live(self) -> tuple[tuple[str, Hashable], ...]:
        """The copies the raw table `P·w` reaches from the root through positive weight (`α > 0` at the root)."""
        return self._named(self.raw_reach)

    def _named(self, mask: np.ndarray) -> tuple:
        st = self.weighting.states
        return tuple((self.grammar.rules[y // self.n_states], st[y % self.n_states]) for y in np.flatnonzero(mask))

    def trim_is_live(self) -> bool:
        """VII.56(a)'s condition: `Z < ∞` and every copy the raw table reaches through
        positive weight has a nonzero tree total — exactly when the trim part is the raw table's live part.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_trim_theory`."""
        flat = self.log_totals.ravel()
        return bool(self.log_total < np.inf and np.all(flat[self.raw_reach] > -np.inf))

    def live_part_agrees(self) -> bool:
        """The agreement read directly: the same copies, the same kept start
        states, and at every raw-reached copy the same productions of positive weight.

        Lean: the left side of `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_trim_theory`."""
        if not np.array_equal(self.trim_mask, self.raw_reach):
            return False
        if not np.array_equal(self.start_law > 0, self.weighting.start_weight > 0):
            return False
        for y in np.flatnonzero(self.raw_reach):
            for e in self.by_copy[int(y)]:
                if (self.log_rows[e] > -np.inf) != (self.e_logw[e] > -np.inf):
                    return False
        return True

    def log_image_mass(self, derivation: Derivation) -> float:
        """`ln(P(τ)·W(τ)/Z)`, the image's mass at `τ` (VII.56(b)).

        Lean: `PricedGrammars.Book.ChapterVII.weightingDrawLaw_singleton_eq`."""
        return log_probability(self.priced, derivation) + self.weighting.log_run_weight(derivation) - self.log_total

    def log_normaliser(self) -> float:
        """`ln Z`."""
        return float(self.log_total)

    # -- the size-weighted check and the trim part as a grammar -----------------------------------------

    def trim_grammar(self) -> tuple[Grammar, np.ndarray, list]:
        """The trim part as a grammar: the fresh root (one production per start state of positive start law),
        the trim copies and their transitions of positive named-law weight; with the log of the named law's
        rows (the root's row the start law) and each production's entry (None at the root). Refused when the trim part is not formed (`Z ∈ {0, ∞}`)."""
        if not np.any(self.start_law > 0):
            raise Refused(self._why_no_image())
        rules: dict[str, list] = {ROOT: []}
        entries: list[int | None] = []
        rows: list[float] = []
        for qi in np.flatnonzero(self.start_law > 0):
            rules[ROOT].append([Ref(self.copy_name(int(self.root_copies[qi])))])
            entries.append(None)
            rows.append(math.log(self.start_law[qi]))
        for y in np.flatnonzero(self.trim_mask):
            alts = rules.setdefault(self.copy_name(int(y)), [])
            for e in self.by_copy[int(y)]:
                if self.log_rows[e] > -np.inf:
                    alts.append(self._body(e))
                    entries.append(e)
                    rows.append(float(self.log_rows[e]))
        grammar = Grammar(rules, start=ROOT)
        if len(grammar.productions) != len(entries):
            raise SolveFailed("the trim part lost a production: internal inconsistency")
        return grammar, np.array(rows, dtype=float), entries

    def size_total(self) -> float:
        """`Σ_τ |τ|·P(τ)·W(τ)` (VII.56(b)'s hypothesis): `Z` times the named law's expected size below the root on
        the trim part, the expected sizes checked by a certified vector (`linear.certified_expected_size`);
        `inf` when `Z = ∞` or the named law on the trim part is certified not subcritical; `0` at `Z = 0`.
        `Undecided` when the floats cannot tell (a law within rounding of critical, witness C)."""
        verdict, log_value, reason = self._size_verdict()
        if verdict == "undecided":
            raise Undecided(reason)
        return from_log(log_value, f"{self.weighting.name}: the size-weighted total", "log_total")

    def size_finite(self) -> bool | None:
        """Whether the size-weighted total is finite: True, False, or None when the floats cannot tell."""
        return {"finite": True, "infinite": False, "undecided": None}[self._size_verdict()[0]]

    def _size_verdict(self) -> tuple[str, float, str]:
        if self._size is None:
            self._size = self._size_check()
        return self._size

    def _size_check(self) -> tuple[str, float, str]:
        """The verdict (`"finite"`, `"infinite"`, `"undecided"`), the logarithm of the total, and the reason."""
        if self.refused:
            return "finite", -math.inf, ""
        if self.log_total == np.inf:
            return "infinite", float("inf"), ""
        if not self.certified:
            return "undecided", float("nan"), ("the copy totals are within rounding of critical, so the size-weighted "
                                               f"total cannot be certified finite: {self.undecided}")
        grammar, rows, _ = self.trim_grammar()
        M = mean_matrix(grammar, np.exp(rows), sparse=True)
        try:
            z, cert = certified_expected_size(M, blocks(grammar))
        except Undecided as err:
            return "undecided", float("nan"), f"the named law on the trim part is within rounding of critical: {err}"
        if z is None:
            if cert is not None and cert.infinite:
                return "infinite", float("inf"), ""
            return "undecided", float("nan"), "the named law on the trim part is too close to critical for double precision"
        root = grammar.rule_index(ROOT)
        return "finite", self.log_total + math.log(z[root] - 1.0), ""

    def _why_no_image(self) -> str:
        if self.refused:
            return (f"{self.weighting.name}: Z = 0, the refusal (VII.56(b)): no derivation has positive weight "
                    "P(τ)·W(τ), the root is not generating through positive weight")
        if self.log_total == np.inf:
            return f"{self.weighting.name}: Z = ∞, no law is named (VII.56(a): the start law vanishes)"
        return f"{self.weighting.name}: the trim part is not formed"

    def require_image(self) -> None:
        """Refuse unless VII.56(b)'s hypotheses hold: `Z > 0` (else the refusal), `Z < ∞`, the totals
        certified and the size-weighted total certified finite (else `Refused` / `Undecided`)."""
        if self.refused or not np.isfinite(self.log_total):
            raise Refused(self._why_no_image())
        verdict, _, reason = self._size_verdict()
        if verdict == "undecided":
            raise Undecided(reason)
        if verdict == "infinite":
            raise Refused(f"{self.weighting.name}: the size-weighted total Σ|τ|·P(τ)·W(τ) is infinite: the named law "
                          "on the trim part is not subcritical, so no draw law (VII.56(b); witness C)")

    # -- the top-down draw of the image (read by `draw.Drawer`, the caller's entry) ---------------------

    def _tables(self) -> dict[int, tuple[np.ndarray, np.ndarray]]:
        if self._draw_tables is None:
            out = {}
            for y in np.flatnonzero(self.trim_mask):
                es = np.array([e for e in self.by_copy[int(y)] if self.log_rows[e] > -np.inf], dtype=np.int64)
                w = np.exp(self.log_rows[es] - np.max(self.log_rows[es]))
                out[int(y)] = (es, np.cumsum(w) / w.sum())
            start = np.cumsum(self.start_law) / self.start_law.sum()
            out[-1] = (np.arange(self.n_states), start)
            self._draw_tables = out
        return self._draw_tables

    def draw(self, rng: np.random.Generator, labels: list | None = None) -> Derivation:
        """One derivation of the image `P·W/Z`, drawn top-down over the trim part: the root's state by the start
        law, then at each copy a transition by its named row; the labels forgotten (appended in preorder to
        `labels` when given)."""
        tables = self._tables()
        qs, cum = tables[-1]
        qi = int(qs[min(int(np.searchsorted(cum, rng.random(), side="right")), len(qs) - 1)])
        stack = [int(self.root_copies[qi])]
        sequence: list[int] = []
        while stack:
            y = stack.pop()
            es, cum = tables[y]
            e = int(es[min(int(np.searchsorted(cum, rng.random(), side="right")), len(es) - 1)])
            sequence.append(int(self.e_prod[e]))
            if labels is not None:
                labels.append(self.weighting.states[y % self.n_states])
            stack.extend(reversed(self.e_kids[e]))
        return assemble(self.grammar.productions, sequence)

    def oracle(self) -> Any:
        """TEST ORACLE (VII.56(b), the door): the trim part priced at its door share vector,
        read off the named law's rows by the chart (IMPORT on the trim part). Never used to draw.

        Lean: `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_door_theory`."""
        grammar, rows, _ = self.trim_grammar()
        return grammar.import_probabilities(np.exp(rows))


def _float_least_solution(grammar: Grammar, log_coef: np.ndarray) -> np.ndarray:
    """`ln x` of the least solution of the tree system in floats (not certified): Newton's method from zero (the
    iterates rise to the least solution of a monotone polynomial system), a Kleene sweep where a Newton step
    fails. Used only where the certified solve is undecided (a system within rounding of critical)."""
    C = grammar.C_sparse.tocsr()
    rule_of = np.asarray(grammar.prod_rule)
    a = np.exp(log_coef)
    nR = len(grammar.rules)
    x = np.zeros(nR)

    def f_and_jac(x):
        with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
            mono = np.ones(len(a))
            for p in range(len(a)):
                cols, cnt = C.indices[C.indptr[p]:C.indptr[p + 1]], C.data[C.indptr[p]:C.indptr[p + 1]]
                mono[p] = np.prod(x[cols] ** cnt)
            fx = np.bincount(rule_of, weights=a * mono, minlength=nR)
            J = np.zeros((nR, nR))
            for p in range(len(a)):
                cols, cnt = C.indices[C.indptr[p]:C.indptr[p + 1]], C.data[C.indptr[p]:C.indptr[p + 1]]
                for S, k in zip(cols, cnt):
                    rest = np.prod([x[T] ** (m - (T == S)) for T, m in zip(cols, cnt)])
                    J[rule_of[p], S] += a[p] * k * rest
        return fx, J

    for _ in range(NEWTON_STEPS):
        fx, J = f_and_jac(x)
        try:
            step = np.linalg.solve(np.eye(nR) - J, fx - x)
        except np.linalg.LinAlgError:
            step = fx - x
        if not np.all(np.isfinite(step)) or np.any(step < -1e-300):
            step = fx - x
        new = x + np.maximum(step, 0.0)
        if np.max(np.abs(new - x)) <= 1e-16 * max(1.0, float(np.max(np.abs(x)))):
            x = new
            break
        x = new
    with np.errstate(divide="ignore"):
        return np.log(x)
