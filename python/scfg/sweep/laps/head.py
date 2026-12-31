"""The head-exact repeat measure (V.D22, V.31(c)): the heavy derivations counted exactly, the light tail by collisions.

**The gap.** The collision measure counts coinciding PAIRS among the run's draws. A derivation `τ` drawn `m`
times gives `m(m−1)/2` pairs but `m − 1` repeats, so the pairs dominate the repeats (V.31(c)) and agree while
nothing is drawn three times. On a heavy derivation (`N·Q(τ) ≫ 1`) they part by about `N·Q(τ)/2`; the heavy
derivations are the short ones.

**The head.** `heavy_head` lists the derivations from the start whose mass under a pricing is at least a
threshold, in non-increasing mass order, by best-first search over partial derivations with no size read: a
partial derivation is the productions chosen so far in preorder and the rules still unexpanded, its priority the
chosen log mass plus `Σ V(R)` over the unexpanded rules, `V(R) = max_p Q(p|R) Π_S V(S)^{c_p(S)}` the mass of the
best derivation of `R` (solved in logs by max-plus sweeps). `heavy_head_forced` is the same walk on a forced law
(`forced.py`), whose masses are sums over decorations: the bound is a SUM over the labels and a MAX over the
structure — the partial tree's value computed by the law's own node recursion (each expanded node at its
production's conditional probability at every label, summed over the label transitions; each pending rule at `W`,
`ForcedLaw.leaf`), recomputed along the path from the expanded node to the root only. The bound never rises along
the walk, so a partial derivation whose bound is below the threshold is dropped, and once none is left every
derivation not listed is lighter. The bounds are sums of float logarithms: a partial derivation is dropped only when its
bound is below the threshold by more than the rounding of its own sums (`_walk_pad`), so a derivation at the threshold,
or within that rounding below it, is listed.

**The measure.** For a head derivation `τ` with per-draw probability `a_i = μ_i(τ)` in stage `i` (`n_i` draws, the
candidate `Q` last)

    coll_τ = Σ_i C(n_i,2) a_i² + Σ_{i<i′} n_i n_{i′} a_i a_{i′},      rep_τ = Σ_i n_i a_i − 1 + Π_i (1 − a_i)^{n_i},

the expected pairs and the expected repeats of `τ`; `0 ≤ rep_τ ≤ coll_τ`. `HeadExactMeasure` reads

    ℛ_H(N; Q) = ℛ(N; Q) − N⁻¹ Σ_{τ∈H} coll_τ + N⁻¹ Σ_{τ∈H} rep_τ,

the collision measure with the head's pairs replaced by its repeats: a repeat measure — every per-derivation clause
(M1)–(M5) of V.D13(b) holds for both pieces, zeros included; (M6) holds as an inequality (V.38) — between the exact
repeat fraction and the collision measure. The head is CUMULATIVE across a run (`unite`): once in, a derivation stays and is scored exactly (its mass
under every law by `ForcedLaw.log_mass`) at every later stage.

## Implements
V.D22 (the heavy head, its walk under the sum-over-labels bound, the cumulative head, the
measure, read through certified readings), V.D13 and V.31(c) (a repeat measure dominating the repeat fraction),
V.38 (the book's theorems `PricedGrammars.Book.ChapterV.exactMeasure_reading_le_headExactReading`–`PricedGrammars.Book.ChapterV.headExactTotal_stageReadHead_succ_le_and_summable`, `PricedGrammars.Book.ChapterV.repeatFraction_le_of_headExactReading_le`: (M1)–(M5) at every fixed finite head, (M6) as an inequality with
the cumulative head).

## Scope
A reading is valid at any FIXED finite head `H` (V.38): `HeadExactMeasure.reading(q, head)` takes the head per
reading, and the head-exact reading is antitone in the head. The stage's search refreshes the head before every
stop test (V.D22, V.D24) and reads a law at the stage's RUNNING union — `ℋ_{j−1}` united with every walk this
stage's stop test has made so far, the law's own walk last — a head containing V.D22's `ℋ_{j−1} ∪ ℋ_{1/N}(Q)`
(V.40, the book's theorem `PricedGrammars.Book.ChapterV.exists_setting_headExactReading_le`, reads `H₀ ∪ heavyHeadFinset`); a larger head reads lower, never invalidly, so a reading depends on the
order of the stage's visits, never on a draw. A head is complete only when no derivation outside it has mass at or
above the threshold; a walk stopped by its caps (`cap` derivations, `cap · EXPANSIONS` expansions, `walk_cap`
count-vector entries recomputed — `WALK_WORK` by default — or the heap's size) says so. Every cap counts work, never
time, so a stage stays a function of its inputs. The bracket of a reading is CERTIFIED: the collision
bracket's ends moved by the head's terms read at the outward brackets of the head masses
(`head_mass_bracket`, `ForcedLaw.log_masses_bracket`) — `coll_τ` and `rep_τ` are nondecreasing in every mass —,
each term padded for its own rounding and every sum rounded outward, so `ℛ̄ ≤ δ` (`met`) carries a true upper end
(V.41, the book's theorem `PricedGrammars.Book.ChapterV.search_met_headExactReading_le`).
"""

from __future__ import annotations

import heapq
import math
import time
from dataclasses import dataclass, field
from typing import Any

import numpy as np
import scipy.sparse as sp

from ...derivation import Derivation, assemble
from ...draw import pricing_rows
from ...errors import InvalidArgument, SolveFailed, WrongType
from ...grammar import Grammar
from ...moves.frame import read_pricing
from ...moves.inputs import kind_of, real_number, require_skeleton
from ...priced import PricedGrammar
from ...sample import whole_number
from .collision import CollisionMeasure, Reading
from .forced_law import LEAF_LABELS, ForcedLaw

EPS = 2.0 ** -52
SLACK = 1e-12  # tolerance of `0 <= rep <= coll` against the rounding of the sums
HEAP_PER_CAP = 64  # the search heap may hold this many partials per (listed derivation × production of a rule)
EXPANSIONS = 64  # a forced walk expands at most this many partials per derivation it may list
WALK_WORK = 1 << 24  # the default walk cap: the count-vector entries a forced walk recomputes along its paths


@dataclass(frozen=True, eq=False)
class Head:
    """The heavy head: `derivations` with `Q(τ) ≥ threshold` in non-increasing mass order, their `masses`,
    `counts` (`c_τ(p)`, derivations × productions, sparse), `complete` (nothing outside is at or above
    the threshold) and the `grammar` they are derivations of. A derivation lighter than the threshold by no more than
    the rounding of its log mass is listed too."""

    derivations: tuple[Derivation, ...]
    masses: np.ndarray
    complete: bool
    threshold: float
    counts: sp.csr_matrix = field(repr=False)
    grammar: Grammar | None = field(default=None, repr=False)

    def __len__(self) -> int:
        return len(self.derivations)

    def log_mass(self, q: PricedGrammar) -> np.ndarray:
        """`ln q(τ)` for each head derivation: the production counts against `q`'s log-probabilities. `q` is a pricing
        on the head's skeleton (or a record that carries one); one on another skeleton is refused."""
        q = read_pricing(q)
        _require_head(self, q)
        return self.counts @ pricing_rows(q).log

    def mass(self, q: PricedGrammar) -> np.ndarray:
        """`q(τ)` for each head derivation."""
        with np.errstate(under="ignore"):
            return np.exp(self.log_mass(q))


def best_log_masses(q: PricedGrammar) -> np.ndarray:
    """`ln V(R)`, the mass of the best derivation of each rule, by max-plus sweeps to the fixed point."""
    q = read_pricing(q)
    g = q.grammar
    log_p = pricing_rows(q).log
    r = g.prod_rule
    best = np.full(len(g.rules), -np.inf)
    for _ in range(len(g.rules) + 1):
        row = log_p + g.C_sparse @ best
        new = np.full(len(g.rules), -np.inf)
        np.maximum.at(new, r, row)
        if np.array_equal(new, best):
            return best
        best = new
    raise SolveFailed("the best-derivation masses did not settle in as many sweeps as there are rules")


def _threshold(threshold: Any) -> float:
    threshold = real_number(threshold, "a head's threshold")
    if not 0 <= threshold < 1:
        raise InvalidArgument(f"a head's threshold lies in [0, 1), got {threshold}")
    return threshold


def _require_head(head: Any, law: Any) -> None:
    if not isinstance(head, Head):
        raise WrongType(f"expected a Head (heavy_head(...)), got {kind_of(head)}")
    g = law.grammar if isinstance(law, PricedGrammar) else law.sk.grammar
    if head.grammar is not None:
        require_skeleton(g, head.grammar, "the head")
    if head.counts.shape[1] != len(g.productions):
        raise InvalidArgument("the head is one of another grammar: its derivations are not the law's")


def _walk_pad(nodes: int, rules: int, terms: float, floor: float) -> float:
    """The rounding allowance of a walk's bound at a partial derivation of `nodes` expanded nodes: each node, and each
    of the at most `rules` levels of a pending rule's best completion, adds logarithms and log-sums of at most `terms`
    terms, every partial sum that matters lying within `|floor|` of zero (a mass is at most one), so its error is at
    most `16 u (terms + 8)(1 + |floor|)` (the pad of a node's log-sum, `forced_skeleton._pad`)."""
    return 8.0 * EPS * (nodes + rules + 1) * (terms + 8.0) * (1.0 + abs(floor))


def heavy_head(q: PricedGrammar, threshold: float, cap: int) -> Head:
    """The derivations from the start with `Q(τ) ≥ threshold`, heaviest first, at most `cap` of them."""
    q, threshold, cap = read_pricing(q), _threshold(threshold), whole_number(cap, "a head's cap", least=1)
    g = q.grammar
    log_p = pricing_rows(q).log
    best = best_log_masses(q)
    kids = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
    rule_prods: list[list[int]] = [[] for _ in g.rules]
    for k, rule in enumerate(g.prod_rule):
        if np.isfinite(log_p[k]):
            rule_prods[int(rule)].append(k)
    floor = math.log(threshold) if threshold > 0 else -math.inf
    widest = max(len(ks) for ks in kids)

    def least(nodes: int) -> float:  # the least bound a partial derivation of so many nodes is kept at
        return floor - _walk_pad(nodes, len(g.rules), widest, floor) if threshold > 0 else floor

    limit = cap * max(len(ps) for ps in rule_prods) * HEAP_PER_CAP
    start = g.start_index
    tie = 0
    # (−priority, tie, chosen log mass, Σ V over pending, pending rules in preorder, chosen productions)
    heap = [(-best[start], tie, 0.0, float(best[start]), (start,), ())] if best[start] >= least(0) else []
    found: list[tuple[int, ...]] = []
    log_mass: list[float] = []
    complete = True
    while heap:
        _, _, chosen_mass, pending_best, pending, chosen = heapq.heappop(heap)
        if not pending:
            found.append(chosen)
            log_mass.append(chosen_mass)
            if len(found) >= cap:
                complete = not heap
                break
            continue
        rule = pending[0]
        keep = least(len(chosen) + 1)
        for k in rule_prods[rule]:
            below = sum(best[s] for s in kids[k])
            new_mass = chosen_mass + log_p[k]
            new_best = pending_best - best[rule] + below
            if new_mass + new_best < keep:
                continue
            tie += 1
            heapq.heappush(heap, (-(new_mass + new_best), tie, new_mass, new_best,
                                  tuple(kids[k]) + pending[1:], chosen + (k,)))
        if len(heap) > limit:
            complete = False
            break
    ref_count = [len(ks) for ks in kids]
    derivations = tuple(assemble(g.productions, ch, ref_count) for ch in found)
    return Head(derivations, np.exp(np.array(log_mass, dtype=float)), complete, float(threshold), _counts(g, found), g)


def _counts(g, chosen: list[tuple[int, ...]]) -> sp.csr_matrix:
    rows = np.repeat(np.arange(len(chosen)), [len(ch) for ch in chosen])
    cols = np.fromiter((k for ch in chosen for k in ch), dtype=np.int64, count=len(rows))
    counts = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(chosen), len(g.productions)))
    counts.sum_duplicates()
    return counts


def _preorder(derivation: Derivation, position) -> tuple[int, ...]:
    return tuple(position[node.production.key] for node in derivation.nodes())


def head_masses(law: Any, head: "Head") -> np.ndarray:
    """`law(τ)` for each head derivation: a pricing by its production counts, a forced law by `log_mass`."""
    law = _read_law(law)
    if isinstance(law, PricedGrammar):
        return head.mass(law)
    _require_head(head, law)
    with np.errstate(under="ignore"):
        return np.exp(law.log_masses(head.derivations))


def _read_law(law: Any) -> Any:
    """A head's law: a pricing (a record's is read) or a forced law."""
    return law if hasattr(law, "log_masses_bracket") else read_pricing(law, "a pricing or a ForcedLaw")


def head_mass_bracket(law: Any, head: "Head") -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """`(lower, value, upper)` of `law(τ)` per head derivation, outward: the log masses bracketed by their
    a-priori rounding pads (a pricing: the production counts against its log-probabilities; a forced law:
    `ForcedLaw.log_masses_bracket`), the exponential rounded outward, the ends clipped to `[0, 1]`."""
    law = _read_law(law)
    _require_head(head, law)
    if isinstance(law, PricedGrammar):
        logp = pricing_rows(law).log
        safe = np.where(np.isfinite(logp), logp, 0.0)
        val = head.counts @ logp
        mag = abs(head.counts) @ np.abs(safe)
        terms = np.diff(head.counts.indptr) + 8.0
        pad = 16.0 * EPS * terms * (1.0 + mag)
        lo_log, hi_log = val - pad, val + pad
    else:
        lo_log, hi_log = law.log_masses_bracket(head.derivations) if len(head) else (np.zeros(0), np.zeros(0))
        val = None
    with np.errstate(under="ignore", over="ignore"):
        value = head_masses(law, head) if val is None else np.exp(val)
        lower = np.clip(np.exp(lo_log) * (1.0 - 4 * EPS), 0.0, 1.0)
        upper = np.clip(np.exp(hi_log) * (1.0 + 4 * EPS), 0.0, 1.0)
    return lower, value, upper


class _Node:
    """A node of a partial derivation (persistent: a step copies the path from the expanded node to the root)."""

    __slots__ = ("kids", "nodes", "pending", "prod", "rule", "value")

    def __init__(self, rule: int, prod: int, kids: tuple, value, pending: int):
        self.rule, self.prod, self.kids, self.value, self.pending = rule, prod, kids, value, pending
        self.nodes = 0 if prod < 0 else 1 + sum(k.nodes for k in kids)  # the expanded nodes


def heavy_head_forced(law: ForcedLaw, threshold: float, cap: int, walk_cap: int = WALK_WORK) -> Head:
    """The derivations from the start with `law(τ) ≥ threshold` (masses summed over decorations), heaviest first,
    at most `cap` of them, the walk's work at most `walk_cap` count-vector entries (V.D22). The base setting walks the
    caller's pricing (`heavy_head`)."""
    if not isinstance(law, ForcedLaw):
        raise WrongType(f"heavy_head_forced walks a ForcedLaw, got {kind_of(law)}; a pricing's head is heavy_head's")
    threshold = _threshold(threshold)
    cap, walk_cap = whole_number(cap, "a head's cap", least=1), whole_number(walk_cap, "the walk cap", least=1)
    if law.is_base:
        return heavy_head(law.base, threshold, cap)
    return _forced_walk(law, threshold, cap, walk_cap)


def _forced_walk(law: ForcedLaw, threshold: float, cap: int, walk_cap: int = WALK_WORK) -> Head:
    """The best-first walk on a forced law under the sum-over-labels bound (any setting, the base's included)."""
    sk = law.sk
    g = sk.grammar
    tops = [law.ranges.top(i) + 1 for i in range(len(sk.cyclic))]
    count_cap = [tops[sk.cyc[R]] if sk.cyc[R] >= 0 else None for R in range(sk.n_rules)]
    leaves: dict[int, _Node] = {}

    def leaf(R: int) -> _Node:
        node = leaves.get(R)
        if node is None:
            node = leaves[R] = _Node(R, -1, (), law.leaf(R), 1)
        return node

    floor = math.log(threshold) if threshold > 0 else -math.inf
    counts, refs = max(tops, default=1), max(len(ks) for ks in sk.children)

    def least(nodes: int) -> float:  # the least bound a partial derivation of so many nodes is kept at
        if not threshold > 0:
            return floor
        return floor - _walk_pad(nodes, sk.n_rules, min(counts, nodes + LEAF_LABELS) + refs, floor)

    limit = cap * max(len(ps) for ps in sk.rule_prods) * HEAP_PER_CAP
    budget = cap * EXPANSIONS
    root = leaf(sk.start)
    tie = 0
    top = law.root_value(root.value)
    heap = [(-top, tie, root)] if top >= least(0) else []
    found: list[_Node] = []
    complete = True
    expanded = work = 0
    while heap:
        neg, _, node = heapq.heappop(heap)
        if not node.pending:
            found.append(node)
            if len(found) >= cap:
                complete = not heap
                break
            continue
        expanded += 1
        if expanded > budget:
            complete = False
            break
        path = []  # (ancestor, position of the child followed)
        at = node
        while at.prod >= 0:
            i = next(i for i, kid in enumerate(at.kids) if kid.pending)
            path.append((at, i))
            at = at.kids[i]
        R = at.rule
        for p in sk.rule_prods[R]:
            kids = tuple(leaf(S) for S in sk.children[p])
            new = _Node(R, p, kids, law.node_value(R, p, [k.value for k in kids], count_cap[R]), len(kids))
            for anc, i in reversed(path):
                kids2 = anc.kids[:i] + (new,) + anc.kids[i + 1:]
                value = law.node_value(anc.rule, anc.prod, [k.value for k in kids2], count_cap[anc.rule])
                work += len(value[0]) if count_cap[anc.rule] is not None else 1
                new = _Node(anc.rule, anc.prod, kids2, value, sum(k.pending for k in kids2))
            priority = min(law.root_value(new.value), -neg)
            if not priority >= least(new.nodes):
                continue
            tie += 1
            heapq.heappush(heap, (-priority, tie, new))
        if len(heap) > limit or work > walk_cap:
            complete = False
            break
    chosen = []
    for top in found:
        seq, stack = [], [top]
        while stack:
            nd = stack.pop()
            seq.append(nd.prod)
            stack.extend(reversed(nd.kids))
        chosen.append(tuple(seq))
    derivations = tuple(assemble(g.productions, ch, sk.ref_count) for ch in chosen)
    masses = np.exp(law.log_masses(derivations)) if derivations else np.zeros(0)
    return Head(derivations, masses, complete, float(threshold), _counts(g, chosen), g)


def unite(earlier: "Head | None", later: Head, law: Any) -> Head:
    """The cumulative head (V.D22): `earlier`'s derivations, then `later`'s not already held; `masses` under `law`,
    `complete` and `threshold` the later walk's."""
    law = _read_law(law)
    for head in (later,) if earlier is None else (earlier, later):
        _require_head(head, law)
    if earlier is None or not len(earlier):
        derivations = later.derivations
    else:
        held = set(earlier.derivations)
        derivations = earlier.derivations + tuple(d for d in later.derivations if d not in held)
    g = law.grammar if isinstance(law, PricedGrammar) else law.sk.grammar
    position = g.production_positions
    chosen = [_preorder(d, position) for d in derivations]
    head = Head(derivations, np.zeros(len(derivations)), later.complete, later.threshold, _counts(g, chosen), g)
    return Head(derivations, head_masses(law, head), later.complete, later.threshold, head.counts, g)


class HeadExactMeasure(CollisionMeasure):
    """The head-exact repeat measure of one stage (V.D22): the collision measure with the pairs of a head `H`
    replaced by its repeats. `N`, `own` and `history` are the collision measure's (pricings, or forced laws of one
    base); the head is given per reading (the stage refreshes it before every stop test), or once here as the
    default. The history's masses on a head derivation are computed once and kept."""

    def __init__(self, N: int, own: int, history: tuple[tuple[Any, int], ...], head: Head | None = None):
        t0 = time.perf_counter()
        super().__init__(N, own, history)
        self.head = head
        self._memo: dict = {}  # derivation -> its masses under the history laws
        self.head_seconds = time.perf_counter() - t0  # the head's scoring under the history, and readings so far

    def collision(self, q: Any) -> Reading:
        """The collision reading `ℛ_c(N; Q)` (no head) with its certified bracket."""
        return CollisionMeasure.reading(self, q)

    def _history(self, head: Head) -> np.ndarray:
        """`μ_i(τ)` per head derivation (rows) and history law (columns), as `(3, rows, columns)`: lower / value /
        upper."""
        new = [i for i, d in enumerate(head.derivations) if d not in self._memo]
        if new and self.history:
            sub = Head(tuple(head.derivations[i] for i in new), np.zeros(len(new)), True, head.threshold,
                       head.counts[new], head.grammar)
            cols = np.stack([np.stack(head_mass_bracket(mu, sub)) for mu, _ in self.history], axis=-1)  # (3, new, h)
            for k, i in enumerate(new):
                self._memo[head.derivations[i]] = cols[:, k, :]
        if not self.history or not len(head):
            return np.zeros((3, len(head), len(self.history)))
        return np.stack([self._memo[d] for d in head.derivations], axis=1).reshape(3, len(head), len(self.history))

    def _terms(self, a: np.ndarray, a_j: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """`(coll_τ, rep_τ, err_τ)` at the history masses `a` (rows × laws) and the candidate's `a_j`, in floats:
        `err_τ` bounds the rounding of `rep_τ` (its sums, logs and `expm1`; the standard model)."""
        n = np.array([m for _, m in self.history], dtype=float)
        hist_draws = a @ n  # Σ_{i<j} n_i a_i
        pairs = (a * a) @ (n * (n - 1) / 2)
        if len(n) > 1:
            na = a * n
            pairs = pairs + (na.sum(axis=1) ** 2 - (na * na).sum(axis=1)) / 2
        with np.errstate(divide="ignore"):
            log_miss = np.log1p(-a) @ n if len(n) else np.zeros(len(a_j))
        nj = self.own
        coll = pairs + nj * (nj - 1) / 2 * a_j * a_j + nj * a_j * hist_draws
        with np.errstate(divide="ignore", invalid="ignore"):
            miss = log_miss + nj * np.log1p(-a_j)
        draws = hist_draws + nj * a_j
        rep = draws + np.expm1(miss)
        terms = 2.0 * len(n) + 16.0
        err = 16.0 * EPS * terms * (1.0 + draws + np.where(np.isfinite(miss), np.abs(miss), 0.0))
        return coll, rep, err

    def pair_and_repeat(self, a_j: np.ndarray, head: Head | None = None) -> tuple[np.ndarray, np.ndarray]:
        """`(coll_τ, rep_τ)` for each head derivation at the candidate's probabilities `a_j` (floats)."""
        head = self.head if head is None else head
        coll, rep, _ = self._terms(self._history(head)[1], np.asarray(a_j, dtype=float))
        slack = SLACK * (1.0 + np.abs(coll))
        if np.any(rep < -slack) or np.any(rep > coll + slack):
            raise SolveFailed("a head derivation's expected repeats left [0, expected pairs]")
        return coll, np.clip(rep, 0.0, None)

    def head_bracket(self, q: Any, head: Head) -> tuple[float, float, float, float, float, float, float]:
        """`N⁻¹ Σ_{τ∈H} coll_τ` and `N⁻¹ Σ_{τ∈H} rep_τ` as `(c_lo, c, c_hi, r_lo, r, r_hi)`, and the head's mass
        under `q` (a float) last; outward: both
        terms are nondecreasing in every mass (`∂rep_τ/∂a_i = n_i (1 − Π (1 − a)^{n − [i]}) ≥ 0`), so each end is
        read at the masses' end of its side; `coll_τ`'s float sum of nonnegative terms is moved by its relative
        rounding pad, `rep_τ` by its absolute one, `0 ≤ rep_τ ≤ coll_τ` clips both; the sums are `math.fsum`
        (correctly rounded) stepped one ulp outward, the division by `N` too."""
        lo, val, hi = head_mass_bracket(q, head)
        a = self._history(head)
        coll, rep, _ = self._terms(a[1], val)
        slack = SLACK * (1.0 + np.abs(coll))
        if np.any(rep < -slack) or np.any(rep > coll + slack):
            raise SolveFailed("a head derivation's expected repeats left [0, expected pairs]")
        rep = np.clip(rep, 0.0, None)
        rel = 16.0 * EPS * (2.0 * len(self.history) + 16.0)
        c_lo_t, r_lo_t, e_lo = self._terms(np.clip(a[0], 0.0, 1.0), lo)
        c_hi_t, r_hi_t, e_hi = self._terms(np.clip(a[2], 0.0, 1.0), hi)
        c_lo_t = c_lo_t * (1.0 - rel)
        c_hi_t = c_hi_t * (1.0 + rel)
        r_lo_t = np.maximum(r_lo_t - e_lo, 0.0)
        r_hi_t = np.minimum(r_hi_t + e_hi, c_hi_t)
        N = float(self.N)
        down = lambda x: math.nextafter(math.nextafter(math.fsum(x), -math.inf) / N, -math.inf)  # noqa: E731
        up = lambda x: math.nextafter(math.nextafter(math.fsum(x), math.inf) / N, math.inf)  # noqa: E731
        return (max(down(c_lo_t), 0.0), float(coll.sum()) / N, up(c_hi_t),
                max(down(r_lo_t), 0.0), float(rep.sum()) / N, up(r_hi_t), float(val.sum()))

    def reading(self, q: Any, head: Head | None = None) -> Reading:
        """`ℛ_H(N; Q)` with its certified bracket at the head `head` (default: the one given at construction): the
        collision reading's certified bracket moved by the head's outward brackets, `ℛ̄ = ℛ̄_c − c̲ + r̄` and
        `ℛ̲ = ℛ̲_c − c̄ + r̲`, each step rounded outward."""
        head = self.head if head is None else head
        if head is None:
            raise InvalidArgument("a head-exact reading needs a head")
        base = super().reading(q)
        t0 = time.perf_counter()
        c_lo, c, c_hi, r_lo, r, r_hi, mass = self.head_bracket(q, head)
        value = max(base.value - c + r, 0.0)
        lower = max(_down(_down(base.lower - c_hi) + r_lo), 0.0)
        upper = _up(_up(base.upper - c_lo) + r_hi)
        self.head_seconds += time.perf_counter() - t0
        return Reading(value, min(lower, value), max(upper, value), base.self_mass, base.cross,
                       head_mass=mass, head_size=len(head), head_complete=head.complete,
                       collision_value=base.value, collision_lower=base.lower, collision_upper=base.upper)


def _up(x: float) -> float:
    return math.nextafter(x, math.inf)


def _down(x: float) -> float:
    return math.nextafter(x, -math.inf)
