"""The spine: charge-pointing a derivation, read in the pricing's own quantities.

A *charge-pointed derivation* from `s` is a derivation `τ` with one node `u` marked, of mass
`P(τ)·γ(p_u)`; the total mass is `Γ̄(s)` (II.51(a)). Normalised by it, the path from the root to the
mark is the *spine* (II.51(b), II.52(b)), a killed chain read off the pricing coordinates:

- at a node of rule `R` it applies `p` with probability `m_p/n_R` (the share vector is the root
  choice of a unit of charge);
- it then stops there with probability `γ(p)/Γ̄(p)`, or moves to a reference of rule `S` in the
  body of `p` with probability `Γ̄(S)/Γ̄(p)` per reference (these sum to one: `Γ̄(p) = γ(p) + Σ_S c_p(S)Γ̄(S)`);
- on rules its kernel is `K(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)` and its killing `d(R)/Γ̄(R)`, `d(R) = ⟨γ⟩_R`,
  at least `γ_min / max_R Γ̄(R) > 0`, so it survives `k` steps with probability at most
  `(1 − γ_min / max_R Γ̄(R))^k`.

Its Green function is the occupation `Σ_k K^k(s, R) = v_s(R)·Γ̄(R)/Γ̄(s)`; its stopping law is
`t_s(p)·γ(p)/Γ̄(s)` on productions and `v_s(R)·d(R)/Γ̄(s)` on rules (at the unit charge, the pointed
law of II.41(b)); the depth of the mark is the chain's lifetime, `P(depth ≥ k) = Σ_R K^k(s, R)`, of
mean `Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1`; and the rules along the path are the chain's trajectory (II.52(d)).
Given the path, the derivations at every off-path reference and at every reference of the marked production
are independent, each with the pricing output's law from its rule (II.52(b)), so the many-to-one
identity `𝔼[Σ_u γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]` (II.51(c), II.52(c)) can be read by drawing the path
from the spine and the other references from the pricing output (`draw_charge_pointed`, `pointed_mean`).

## Implements
G3: II.51(a) (the marked production and rule, the root choice `m_p/n_s`), II.51(b)
(the kernel, its rows and killing, the geometric tail, the occupation, the stopping law,
the witness with occupation `(1, 1/4)` against stopping `(3/4, 1/4)`), II.51(c) and II.52(c) (the
many-to-one identity, read by `pointed_mean`), II.51(d) (the root choice at equal shares is `1/n_R`),
II.52(a)–(b) (the charge-pointed law drawn as the spine with independent references), II.52(d) (the depth
law, its mean, the trajectory).

## Scope
Every quantity is a reading of a plain pricing's coordinates `(γ, m, Γ̄, Γ̄(·))` and its visitation;
a cut pricing is refused (its solved charge `Γ̄` is the expected charge of a piece, not of the derivation, and the
spine is stated at a plain pricing). Nothing is installed and no row is edited: the charge-pointed
law is a measurement of the pricing output; `draw_charge_pointed` hands back draws only (its
Monte Carlo reading of the right side of II.52(c)), and the off-path references are drawn by the plain
drawer of the pricing output. Dense `rules × rules` arrays: for grammars of moderate size.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, UnknownName, WrongType
from ..grammar import Grammar, NamedArray, ProductionMap
from ..linear import blocks, resolvent_solve
from . import common


def _plain(priced: Any) -> Any:
    if getattr(priced, "cut", False):
        raise Refused("the spine is read at a plain pricing: a cut pricing's solved charge is the expected charge of "
                      "a piece of the derivation (II.27(a)), not of the derivation the mark lies in")
    return priced


def _coordinates(priced: Any) -> tuple[Grammar, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """`(grammar, m_p/n_R, γ(p), Γ̄(R), Γ̄(p))` of a plain pricing."""
    _plain(priced)
    g = priced.grammar
    with np.errstate(under="ignore"):
        choice = np.exp(common.logs(priced.shares) - np.log(g.n[g.prod_rule].astype(float)))
    return (g, choice, np.asarray(priced.charge.array, dtype=float),
            np.asarray(priced.solved_charge.array, dtype=float),
            np.asarray(priced.solved_charge_through.array, dtype=float))


def _occupation(g: Grammar, choice: np.ndarray, gbar: np.ndarray, gbar_p: np.ndarray, s: int) -> np.ndarray:
    """`u(R) = Σ_k K^k(s, R)`, the solution of `u = 𝟙_s + Kᵀ u`: the spine's own Green function, read from its
    kernel. It is `v_s(R)·Γ̄(R)/Γ̄(s)`, and unlike the visits `v_s` its entries stay in range at every charge."""
    refs = g.references().tocoo()
    steps = choice[refs.row] * refs.data * (gbar[refs.col] / gbar_p[refs.row])
    K = sp.csr_matrix((steps, (g.prod_rule[refs.row], refs.col)), shape=(len(g.rules),) * 2)
    unit = np.zeros(len(g.rules))
    unit[s] = 1.0
    return resolvent_solve(K, unit, transpose=True, parts=blocks(g))


@dataclass(frozen=True, eq=False)
class SpineKernel:
    """The spine of a priced grammar (II.51(b), the kernel).

    On productions: `choice[(R, i)] = m_p/n_R`, the production applied at a node of rule `R`;
    `stop[(R, i)] = γ(p)/Γ̄(p)`, the chance of stopping having applied it; `moves[(R, i)]`, one pair
    `(S, Γ̄(S)/Γ̄(p))` per reference in body order. On rules: `kernel[R, S] = K(R, S) =
    M(R, S)·Γ̄(S)/Γ̄(R)` (rows and columns in `rules` order) and `killing[R] = d(R)/Γ̄(R)`; each row of
    the kernel plus the killing sums to one, and the killing is at least `killing_floor =
    γ_min / max_R Γ̄(R) > 0`.
    """

    rules: tuple[str, ...]
    kernel: np.ndarray
    killing: NamedArray
    choice: ProductionMap
    stop: ProductionMap
    moves: Mapping[tuple[str, int], tuple[tuple[str, float], ...]]
    killing_floor: float

    def survival(self, k: int, start: str) -> float:
        """`Σ_S K^k(start, S)`: the chance that the spine from `start` survives `k` steps; at most
        `(1 − killing_floor)^k` (II.51(b), the geometric tail)."""
        k = _whole(k, "k")
        if start not in self.rules:
            raise UnknownName(start, self.rules, "rule")
        row = np.zeros(len(self.rules))
        row[self.rules.index(start)] = 1.0
        for _ in range(k):
            row = row @ self.kernel
        return float(row.sum())


def spine_kernel(priced: Any) -> SpineKernel:
    """The spine's kernel on productions and on rules, and its killing (II.51(b), the kernel).

    The production-level chain applies `p` with probability `m_p/n_R`, stops with probability
    `γ(p)/Γ̄(p)` or moves to a reference of rule `S` with probability `Γ̄(S)/Γ̄(p)` per reference; marginalised to
    rules it is `K(R, S) = Σ_p (m_p/n_R)·c_p(S)·Γ̄(S)/Γ̄(p) = M(R, S)·Γ̄(S)/Γ̄(R)`, killed at the rate
    `Σ_p (m_p/n_R)·γ(p)/Γ̄(p) = d(R)/Γ̄(R)`.
    """
    g, choice, gamma, gbar, gbar_p = _coordinates(priced)
    C = g.references().tocsr()
    stop = gamma / gbar_p
    K = np.zeros((len(g.rules), len(g.rules)))
    moves: dict[tuple[str, int], tuple[tuple[str, float], ...]] = {}
    for pos, prod in enumerate(g.productions):
        refs = tuple((S, float(gbar[g.rule_positions[S]] / gbar_p[pos])) for S in prod.refs)
        moves[prod.key] = refs
        R = g.prod_rule[pos]
        for S, c in zip(C.indices[C.indptr[pos]:C.indptr[pos + 1]], C.data[C.indptr[pos]:C.indptr[pos + 1]]):
            K[R, S] += choice[pos] * c * (gbar[S] / gbar_p[pos])
    killing = common.row_sum(g, choice * stop)
    floor = float(gamma.min() / gbar.max())
    K.flags.writeable = False
    return SpineKernel(tuple(g.rules), K, g.rule_map(killing), g.production_map(choice),
                       g.production_map(stop), moves, floor)


def root_choice(priced: Any, rule: str | None = None) -> dict[tuple[str, int], float]:
    """`m_p/n_R` for each production `p` of `rule`: the chance that the root of a charge-pointed
    derivation from `rule` applies `p` (II.51(a), the root choice), equal to the mass
    `P(p|R)·Γ̄(p)` of those derivations over the total `Γ̄(R)`; `1/n_R` at equal shares (II.51(d))."""
    g, choice, _, _, _ = _coordinates(priced)
    R = common.start_index(g, rule)
    return {g.productions[pos].key: float(choice[pos]) for pos in np.flatnonzero(g.prod_rule == R)}


def occupation(priced: Any, start: str | None = None) -> NamedArray:
    """`v_s(R)·Γ̄(R)/Γ̄(s)`: the spine's expected occupation of `R` (II.51(b), the occupation).

    The Green function `Σ_k K^k(s, R)` of the spine kernel: the expected number of nodes labelled `R`
    on the path from the root to the marked node, both ends included, under the charge-pointed law.
    """
    g, choice, _, gbar, gbar_p = _coordinates(priced)
    return g.rule_map(_occupation(g, choice, gbar, gbar_p, common.start_index(g, start)))


@dataclass(frozen=True, eq=False)
class StoppingLaw:
    """The spine's stopping law from a start (II.51(b), the stopping law): `productions[(R, i)] =
    t_s(p)·γ(p)/Γ̄(s)`, the chance that the mark applies `p`; `rules[R] = v_s(R)·d(R)/Γ̄(s)`, the chance
    that it is labelled `R`. Each sums to one."""

    productions: ProductionMap
    rules: NamedArray


def stopping_law(priced: Any, start: str | None = None) -> StoppingLaw:
    """The law of the marked node's production and rule under the charge-pointed law (II.51(a), the
    marked production and rule, normalised; II.51(b), the stopping law; II.52(b), the stopping law
    of the mark).

    `t_s(p)·γ(p)/Γ̄(s)` on productions and `v_s(R)·d(R)/Γ̄(s)` on rules; at the unit charge the law on
    rules is `v_s(R)/Σ_S v_s(S)`, the pointed law of II.41(b).
    """
    g, choice, gamma, gbar, gbar_p = _coordinates(priced)
    # `t_s(p) γ(p)/Γ̄(s) = u(R) (m_p/n_R) (γ(p)/Γ̄(p))`, `u` the occupation: the chain comes to `R`, applies `p` and stops
    u = _occupation(g, choice, gbar, gbar_p, common.start_index(g, start))
    on_productions = u[g.prod_rule] * choice * (gamma / gbar_p)
    return StoppingLaw(g.production_map(on_productions), g.rule_map(common.row_sum(g, on_productions)))


def depth_law(priced: Any, start: str | None = None, kmax: int = 20) -> np.ndarray:
    """`P(depth ≥ k) = Σ_R K^k(s, R)` for `k = 0, …, kmax` (II.52(d), the depth): the chance that the
    mark lies at depth at least `k`, the spine's survival over `k` steps."""
    kmax = _whole(kmax, "kmax")
    kernel = spine_kernel(priced)
    g = priced.grammar
    row = np.zeros(len(g.rules))
    row[common.start_index(g, start)] = 1.0
    out = np.empty(kmax + 1)
    for k in range(kmax + 1):
        out[k] = row.sum()
        row = row @ kernel.kernel
    return out


def mean_depth(priced: Any, start: str | None = None) -> float:
    """`Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1`: the mean depth of the mark under the charge-pointed law, the total
    occupation less the root (II.52(d), the mean)."""
    # less the root before the sum: the expected number of steps, `Σ_R u(R) Σ_p (m_p/n_R) Σ_S c_p(S) Γ̄(S)/Γ̄(p)`,
    # keeps the digits of a mean far below one
    g, choice, _, gbar, gbar_p = _coordinates(priced)
    u = _occupation(g, choice, gbar, gbar_p, common.start_index(g, start))
    refs = g.references().tocoo()
    moves = np.bincount(refs.row, refs.data * (gbar[refs.col] / gbar_p[refs.row]), minlength=len(gbar_p))
    return float(np.sum(u[g.prod_rule] * choice * moves))


def trajectory_probability(priced: Any, rules: Sequence[str]) -> float:
    """`K(s, R_1)·K(R_1, R_2)⋯K(R_{k−1}, R_k)·kill(R_k)` for `rules = (s, R_1, …, R_k)`: the chance that
    the rules along the path to the mark, the mark's rule last, are `rules` (II.52(d), the
    trajectory)."""
    if isinstance(rules, str) or not isinstance(rules, Sequence) or not rules:
        raise WrongType(f"rules is a nonempty sequence of rule names (the start first), got {rules!r}")
    kernel = spine_kernel(priced)
    g = priced.grammar
    idx = [g.rule_index(R) for R in rules]
    value = 1.0
    for a, b in itertools.pairwise(idx):
        value *= kernel.kernel[a, b]
    return float(value * kernel.killing.array[idx[-1]])


@dataclass(frozen=True, eq=False)
class PointedDerivation:
    """A derivation with one node marked: `path` lists, from the root, the reference taken at each
    step (an index into `children`)."""

    derivation: Derivation
    path: tuple[int, ...]

    @property
    def marked(self) -> Derivation:
        """The subtree at the marked node."""
        node = self.derivation
        for j in self.path:
            node = node.children[j]
        return node

    @property
    def depth(self) -> int:
        """The number of steps from the root to the mark."""
        return len(self.path)

    @property
    def rules(self) -> tuple[str, ...]:
        """The rules along the path from the root to the mark, the mark's rule last."""
        node, out = self.derivation, [self.derivation.rule]
        for j in self.path:
            node = node.children[j]
            out.append(node.rule)
        return tuple(out)

    def __repr__(self) -> str:
        return f"<PointedDerivation from {self.derivation.rule!r}: size {self.derivation.size}, mark at depth {self.depth}>"


def draw_charge_pointed(priced: Any, n: int | None = None, seed: Any = None,
                        start: str | None = None):
    """One charge-pointed derivation from `start` (`n=None`) or a tuple of `n` (II.52(a), (b)).

    The path to the mark is drawn from the spine (apply `p` with probability `m_p/n_R`, stop with
    probability `γ(p)/Γ̄(p)`, else move to a reference of rule `S` with probability `Γ̄(S)/Γ̄(p)`), and the
    derivations at every other reference along it and at every reference of the marked production are drawn
    independently from the pricing output's law from their rules: by II.52(b) this is the
    charge-pointed law `P(τ)·γ(p_u)/Γ̄(s)`. A measurement's Monte Carlo reading: it hands back draws
    only and installs nothing.
    """
    from ..sample import generator, sample, whole_number

    count = None if n is None else whole_number(n, "n")
    g, choice, gamma, gbar, gbar_p = _coordinates(priced)
    rng = generator(seed)
    s = common.start_index(g, start)
    by_rule = [np.flatnonzero(g.prod_rule == R) for R in range(len(g.rules))]
    cumulative = []
    for prods in by_rule:
        c = np.cumsum(choice[prods])
        cumulative.append(c / c[-1])
    weights = [np.array([gamma[pos]] + [gbar[g.rule_positions[S]] for S in prod.refs])
               for pos, prod in enumerate(g.productions)]

    def one() -> PointedDerivation:
        R = s
        steps: list[tuple[int, int, list[Derivation]]] = []
        while True:
            prods = by_rule[R]
            k = int(np.searchsorted(cumulative[R], rng.random(), side="right"))
            pos = int(prods[min(k, len(prods) - 1)])
            prod = g.productions[pos]
            w = weights[pos]
            u = rng.random() * w.sum()
            j = int(np.searchsorted(np.cumsum(w), u, side="right"))
            j = min(j, len(w) - 1)
            if j == 0:  # stop: the mark is here; every reference of its production is drawn from the pricing output
                kids = [sample(priced, seed=rng, rule=S) for S in prod.refs]
                node = Derivation(prod, tuple(kids))
                break
            ref = j - 1
            off = [None if i == ref else sample(priced, seed=rng, rule=S) for i, S in enumerate(prod.refs)]
            steps.append((pos, ref, off))
            R = g.rule_positions[prod.refs[ref]]
        path = tuple(ref for _, ref, _ in steps)
        for pos, ref, off in reversed(steps):
            kids = list(off)
            kids[ref] = node
            node = Derivation(g.productions[pos], tuple(kids))
        return PointedDerivation(node, path)

    return one() if count is None else tuple(one() for _ in range(count))


@dataclass(frozen=True)
class PointedMean:
    """`value ≈ Γ̄(s)·𝔼[F] = 𝔼[Σ_u γ(p_u)·F(τ, u)]` from `draws` charge-pointed draws, with its Monte
    Carlo standard error `stderr`."""

    value: float
    stderr: float
    draws: int


def pointed_mean(priced: Any, F: Callable[[PointedDerivation], float], n: int, seed: Any = None,
                 start: str | None = None) -> PointedMean:
    """`Γ̄(s)·𝔼[F]` under the charge-pointed law, the right side of the many-to-one identity
    `𝔼[Σ_u γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]` (II.52(c); II.51(c) for an `F` reading the marked node's
    production and subtree only), by `n` draws of `draw_charge_pointed`.

    `F` takes a `PointedDerivation` and returns a real number (the identity is stated for nonnegative
    `F`). A measurement: nothing is installed.
    """
    if not callable(F):
        raise WrongType(f"F is a function of a PointedDerivation, got {F!r}")
    from ..sample import whole_number

    count = whole_number(n, "n", least=2)
    g = priced.grammar
    scale = float(priced.solved_charge.array[common.start_index(g, start)])
    values = np.array([float(F(x)) for x in draw_charge_pointed(priced, count, seed, start)])
    if not np.all(np.isfinite(values)):
        raise InvalidArgument("F returned a value that is not finite")
    return PointedMean(scale * float(values.mean()), scale * float(values.std(ddof=1)) / math.sqrt(count), count)


def _whole(value: Any, what: str) -> int:
    if isinstance(value, (bool, np.bool_)) or not isinstance(value, (int, np.integer)):
        raise WrongType(f"{what} must be a non-negative int, got {value!r}")
    if value < 0:
        raise InvalidArgument(f"{what} must be a non-negative int, got {value}")
    return int(value)
