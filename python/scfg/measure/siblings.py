"""Sibling mutual information of a law on derivations, given as a weighted corpus.

For a law `μ` on `Der(s)`, a production `p` with two references `i ≠ j` and functions `f`, `g` of
derivations, the sibling mutual information `MI_μ(p; i, j; f, g)` is the mutual information between
`f` of the sub-derivation at reference `i` and `g` of the sub-derivation at reference `j` of a selected node
applying `p`, under `μ` conditioned on such a node existing (II.D18). The node is selected by a rule
that reads nothing below it: the first node applying `p` in pre-order or in breadth-first order.

Under every priced grammar the two sub-derivations are independent, each with the law from the rule
it references, so the mutual information is zero (II.32, G71): a law with positive sibling mutual
information is the law of no charge and no share vector on the skeleton.

    MI = Σ_{x,y} π(x, y) ln(π(x, y) / (π(x) π(y))),

with `π` the joint law of `(f(child_i), g(child_j))` over the derivations that have a selected node,
each derivation weighted by its weight in the corpus.

## Implements
G71 (II.D18, II.32): the measurement; the tests check zero under priced grammars (exactly, on the
enumerated law; within the plug-in bias, on draws) and the positive value of II.40(b)'s witness.

## Scope
The law is a finite weighted list of derivations: an empirical corpus (weights default to one) or an
enumerated law (weights its probabilities). On a sample, by the standard asymptotics of the
plug-in mutual information, the plug-in estimate is biased upward by about `(|X| − 1)(|Y| − 1) / (2n)` nats;
II.32 proves that its expectation is positive, the size is not a result of the book, and nothing here corrects it. `f` and `g` must return hashable values.
"""

from __future__ import annotations

import math
from collections import defaultdict, deque
from collections.abc import Callable, Iterable
from typing import Any

import numpy as np

from ..errors import InvalidArgument, WrongType
from . import common


def sibling_mutual_information(
    corpus: Iterable[Any],
    production: tuple[str, int],
    i: int,
    j: int,
    f: Callable[[Any], Any] | None = None,
    g: Callable[[Any], Any] | None = None,
    weights: Iterable[float] | None = None,
    order: str = "preorder",
) -> float:
    """`MI(p; i, j; f, g)` in nats over a weighted corpus of derivations (II.D18).

    The first node applying `production` (in `order`: `"preorder"` or `"breadth-first"`) is selected
    in each derivation; `f` reads its child at reference `i`, `g` its child at reference `j` (both default to
    the production the child applies). Derivations with no such node are left out.
    """
    if order not in ("preorder", "breadth-first"):
        raise InvalidArgument(f"order must be 'preorder' or 'breadth-first', got {order!r}")
    if i == j:
        raise InvalidArgument("the two references must differ")
    f = f or _root_production
    g = g or _root_production
    if not isinstance(corpus, Iterable):
        raise WrongType(f"a corpus is derivations, one or more in a list, got {corpus!r}")
    corpus = [common.a_derivation(d) for d in corpus]
    weights = [1.0] * len(corpus) if weights is None else [common.number(w, "a derivation's weight") for w in weights]
    if len(weights) != len(corpus) or any(not 0 <= w < math.inf for w in weights):
        raise InvalidArgument("give one finite nonnegative weight per derivation")
    largest = max(weights, default=0.0) or 1.0  # the reading is that of the weights' proportions
    weights = [w / largest for w in weights]
    joint: dict[tuple[Any, Any], float] = defaultdict(float)
    for derivation, weight in zip(corpus, weights):
        node = _selected(derivation, tuple(production), order)
        if node is None or weight == 0:
            continue
        arity = len(node.children)
        if not (0 <= i < arity and 0 <= j < arity):
            raise InvalidArgument(f"production {production} has {arity} references")
        joint[(f(node.children[i]), g(node.children[j]))] += weight
    total = sum(joint.values())
    if total == 0:
        raise InvalidArgument(f"no derivation of the corpus applies {production}")
    left: dict[Any, float] = defaultdict(float)
    right: dict[Any, float] = defaultdict(float)
    for (x, y), mass in joint.items():
        left[x] += mass
        right[y] += mass
    # Σ over the pairs seen of `P ln(P/Q) − P + Q ≥ 0`, `Q` the product of the marginals, and the mass `Q` gives
    # to the pairs never seen: no term cancels another
    seen = [(mass, left[x], right[y]) for (x, y), mass in joint.items()]
    P, a, b = np.array(seen).T / total
    unseen = sum(left[x] / total * right[y] / total for x in left for y in right if (x, y) not in joint)
    return float(np.sum(common.divergence_terms(P, np.log(P / a) - np.log(b), a * b))) + unseen


def _selected(derivation: Any, key: tuple[str, int], order: str) -> Any:
    """The first node applying `key`, in pre-order or breadth-first order; None if there is none."""
    if order == "preorder":
        nodes = derivation.nodes()
    else:
        nodes = _breadth_first(derivation)
    return next((node for node in nodes if node.production.key == key), None)


def _breadth_first(derivation: Any) -> Iterable[Any]:
    queue = deque([derivation])
    while queue:
        node = queue.popleft()
        yield node
        queue.extend(node.children)


def _root_production(derivation: Any) -> tuple[str, int]:
    return derivation.production.key
