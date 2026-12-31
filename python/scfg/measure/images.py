"""Discovery for forgotten images: distinct images among draws, image powered sums, fibres, image pressure.

Let `φ` map the derivations from `s` to images — a forgetting of labels, a finite labelling, the
yield `τ ↦ word`, any map whatever — and write `P^φ` for the image law, `D^φ_N` for the number of
distinct images among `N` independent draws (II.54):

(a) run by run `D^φ_N ≤ D_N`, and merging derivations lowers every powered sum at the orders
    `β ∈ (0, 1]`: `Σ_y P^φ(y)^β ≤ Y_β(s)`, so the image exponent (the least `β` with a finite image
    powered sum) is at most the discovery exponent `β*`;
(b) `𝔼[D^φ_N] ≤ N^β · Σ_y P^φ(y)^β` at every `β ∈ [0, 1]`, hence `≤ N^β · Y_β(s)`;
(c) if at most `K` derivations of the support share an image, the image exponent is `β*` and
    `D_N/K ≤ D^φ_N ≤ D_N`;
(d) if `φ` keeps the size, size stratum by size stratum `S^φ_n(β) ≤ S_n(β)` at `β ∈ (0, 1]` and `≥` at `β ≥ 1`
    (`S_n(β) = Σ_{|τ|=n} P(τ)^β`, `S^φ_n(β) = Σ_{size y=n} P^φ(y)^β`), so the image pressure is at most
    the derivation pressure up to order one and at least it beyond.

A general `φ` is a function of a derivation, so its image law is not a grammar's: the image
quantities here are read by enumerating the derivations from `s` to a size horizon (the canonical
order, II.D24) and grouping them by image. A partial image mass is at most the true one, so the
enumerated powered sum is a LOWER bracket of the image powered sum at `β ∈ (0, 1]`, and `Y_β(s)`
(the powered system, II.11(a)) an upper one.

## Implements
G103: II.54(a) (the count: `distinct_images`; the exponent: `image_powered_sum`'s
bracket, `image_exponent_ceiling`), II.54(b) (the ceiling: `distinct_bound`), II.54(c)
(the fibres read by `fibre_bound`; the exponent at bounded fibres,
`image_exponent_ceiling`), II.54(d) (the pressure: `image_pressure`, size stratum by size stratum).

## Scope
Measurements of the law only: nothing is installed. The enumerated readings are exact up to the
horizon and refused past `MAX_ENUMERATED` derivations; the image exponent of an arbitrary map, the
limits of (b)–(c) and the fibre bound `K` itself (a supremum over every size) are not computable from
a finite enumeration: `fibre_bound` reports the largest fibre seen to the horizon (a lower bound on
`K`), and `image_pressure`'s `rate` is a finite-horizon reading, not certified. The yield's parse
count is not read here.
"""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable, Iterator
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..certify import down, up
from ..errors import InvalidArgument, Refused, WrongType
from . import common
from .counting_sequence import discovery_exponent, pressure

EPS = float(np.finfo(float).eps)
MAX_ENUMERATED = 250_000  # the most derivations an enumerated reading lists


def distinct_images(draws: Iterable[Any], phi: Callable[[Any], Hashable] | None = None) -> int:
    """`D^φ_N`: the number of distinct images `φ(τ)` among the draws (`D_N` when `phi` is None).

    Run by run at most the number of distinct derivations among them (II.54(a), the count)."""
    if phi is not None and not callable(phi):
        raise WrongType(f"phi is a function of a derivation, got {phi!r}")
    if isinstance(draws, (str, bytes)) or not isinstance(draws, Iterable):
        raise WrongType(f"draws are derivations, one or more in a list, got {draws!r}")
    return len({d if phi is None else phi(d) for d in draws})


def _horizon(horizon: Any) -> int:
    if isinstance(horizon, (bool, np.bool_)) or not isinstance(horizon, (int, np.integer)) or horizon < 1:
        raise InvalidArgument(f"the horizon is a positive int (a size), got {horizon!r}")
    return int(horizon)


def _enumerated(priced: Any, horizon: int, start: str | None, log_P: np.ndarray) -> Iterator[tuple[Any, float, int]]:
    """Every derivation from `start` of size at most `horizon`, with the logarithm of its probability at the log rows
    `log_P` (a probability below the smallest double is one like any other) and its size."""
    from ..derivation import positions_in
    from ..enumeration import Canonical

    g = priced.grammar
    rule = g.rules[common.start_index(g, start)]
    canonical = Canonical(g)
    horizon = _horizon(horizon)
    total = sum(canonical.count(n, rule) for n in range(1, horizon + 1))
    if total > MAX_ENUMERATED:
        raise Refused(f"{total} derivations of size at most {horizon}: past MAX_ENUMERATED = {MAX_ENUMERATED}")
    for n in range(1, horizon + 1):
        for r in range(canonical.count(n, rule)):
            d = canonical.unrank(n, r, rule)
            yield d, math.fsum(log_P[positions_in(g, d)]), n


def _log_total(logs: list[float]) -> float:
    """`ln Σ_i e^{l_i}`, the largest term taken out."""
    top = max(logs)
    return top + math.log(math.fsum(math.exp(x - top) for x in logs))


def _image_masses(priced: Any, phi: Callable, horizon: int, start: str | None) -> tuple[list[float], float]:
    """The logarithm of the mass of every image met up to the horizon, not above the exact one (each derivation read
    at the lower row bounds, II.34(c)), and the mass covered."""
    if not callable(phi):
        raise WrongType(f"phi is a function of a derivation, got {phi!r}")
    parts: dict[Hashable, list[float]] = defaultdict(list)
    for d, log_prob, _ in _enumerated(priced, horizon, start, common.log_row_bounds(priced)[0]):
        parts[phi(d)].append(log_prob)
    # each logarithm is within a unit of rounding of its size, and a total within a few of the largest of them
    masses = [_log_total(logs) - 8 * EPS * (1.0 - min(logs)) for logs in parts.values()]
    return masses, min(math.fsum(map(math.exp, masses)), 1.0)


def _order(beta: Any, low_open: bool = True) -> float:
    beta = common.real(beta, "beta")
    if not (0.0 < beta <= 1.0 if low_open else 0.0 <= beta <= 1.0):
        raise InvalidArgument(f"the order is read in {'(0, 1]' if low_open else '[0, 1]'}, got {beta}")
    return beta


@dataclass(frozen=True)
class ImagePoweredSum:
    """`lower ≤ Σ_y P^φ(y)^β ≤ upper` at an order `β ∈ (0, 1]`: `lower` from the derivations of size at
    most the horizon grouped by image (their total mass is `covered`), `upper = Y_β(s)` (`inf` below
    the discovery exponent, and at an order so near it that the floats cannot tell); both ends are rounded
    outward."""

    lower: float
    upper: float
    covered: float
    images: int


def image_powered_sum(priced: Any, phi: Callable, beta: float, horizon: int,
                      start: str | None = None) -> ImagePoweredSum:
    """A bracket of the image powered sum `Σ_y P^φ(y)^β` at `β ∈ (0, 1]` (II.54(a), the exponent).

    The lower end sums `(partial mass)^β` over the images of the derivations of size at most
    `horizon` (each partial mass at most the true one); the upper end is `Y_β(s)`: merging
    derivations lowers every powered sum at these orders. Where the lower end stays bounded as the
    horizon grows while `Y_β(s) = ∞`, the image exponent lies below the discovery exponent.
    """
    beta = _order(beta)
    masses, covered = _image_masses(priced, phi, horizon, start)
    terms = (math.exp(beta * m) * (1.0 - 8 * EPS * (1.0 - beta * m)) for m in masses)
    lower = max(0.0, float(down(math.fsum(terms))))
    upper = common.powered_sum_upper(priced, beta, common.start_index(priced.grammar, start))
    return ImagePoweredSum(lower, upper, covered, len(masses))


def distinct_bound(priced: Any, N: int, beta: float, start: str | None = None,
                   image_sum: float | None = None) -> float:
    """`N^β · Σ_y P^φ(y)^β`, a ceiling on the expected number of distinct images among `N` draws at an
    order `β ∈ [0, 1]` (II.54(b), the ceiling).

    `image_sum` is the image powered sum when the caller holds it (or any upper bound of it);
    by default `Y_β(s)`, which bounds the image powered sum of every map (II.54(a)), at its certified upper end
    (`common.powered_sum_upper`), so the default is a ceiling for every `φ`: `inf` where `Y_β(s)` diverges, and
    where the floats cannot certify it finite. The product is rounded up.
    """
    if isinstance(N, (bool, np.bool_)) or not isinstance(N, (int, np.integer)) or N < 0:
        raise InvalidArgument(f"N is a non-negative int (a number of draws), got {N!r}")
    beta = _order(beta, low_open=False)
    if image_sum is None:
        total = common.powered_sum_upper(priced, beta, common.start_index(priced.grammar, start))
    else:
        total = common.number(image_sum, "image_sum")
        if not total >= 0.0:
            raise InvalidArgument(f"image_sum is a non-negative number, got {image_sum!r}")
    return float(up(float(up(float(N) ** beta)) * total)) if N > 0 and total > 0 else 0.0


def image_exponent_ceiling(priced: Any, start: str | None = None) -> float:
    """`β*`, the discovery exponent: the image exponent of every map is at most it (II.54(a), the
    exponent), and equal to it when at most `K` derivations of the support share an image
    (II.54(c), the exponent at bounded fibres)."""
    return discovery_exponent(priced, start)


@dataclass(frozen=True)
class FibreProfile:
    """The largest fibre seen by size: `by_horizon[n − 1]` is the most derivations of size at most
    `n` that share one image, `n = 1, …, horizon`; `largest` is its last entry,
    a lower bound on the fibre bound `K`."""

    by_horizon: tuple[int, ...]
    largest: int


def fibre_bound(priced: Any, phi: Callable, horizon: int, start: str | None = None) -> FibreProfile:
    """The largest fibre of `φ` among the derivations of the support up to each size (II.54(c)).

    A profile that stays flat is the evidence for bounded fibres (then the image exponent is `β*`,
    the distinct images lie between `D_N/K` and `D_N`, and the image counting function between
    `ν(x)/K` and `ν(Kx)`); a profile that grows, as the yield of W-II.18′ gives, shows unbounded
    fibres. A finite enumeration cannot certify a bound over every size.
    """
    if not callable(phi):
        raise WrongType(f"phi is a function of a derivation, got {phi!r}")
    horizon = _horizon(horizon)
    fibres: dict[Hashable, int] = defaultdict(int)
    largest = 0
    profile = [0] * horizon
    for d, _, n in _enumerated(priced, horizon, start, common.log_output(priced)):  # every one has positive mass
        y = phi(d)
        fibres[y] += 1
        largest = max(largest, fibres[y])
        profile[n - 1] = largest
    for i in range(1, len(profile)):
        profile[i] = max(profile[i], profile[i - 1])
    return FibreProfile(tuple(profile), profile[-1])


@dataclass(frozen=True)
class ImagePressure:
    """The size strata of the image law and of the derivation law at one order `β`, sizes `1, …,
    horizon`: `size_strata[n − 1] = S^φ_n(β)`, `derivation_size_strata[n − 1] = S_n(β)` (exact to the horizon
    for a size-keeping `φ`); `rate = ln S^φ_h(β)/h` at the last nonempty size `h` (a finite-horizon
    reading of the image pressure, not certified); `derivation_pressure = 𝒫(β)`, the certified
    pressure of the derivation law (`-inf` on an acyclic reach)."""

    size_strata: tuple[float, ...]
    derivation_size_strata: tuple[float, ...]
    rate: float
    derivation_pressure: float


def image_pressure(priced: Any, phi: Callable, beta: float, horizon: int,
                   size: Callable[[Any], int] | None = None, start: str | None = None) -> ImagePressure:
    """The image size strata `S^φ_n(β)` of a size-keeping map against the derivation size strata `S_n(β)`, and
    the derivation pressure `𝒫(β)` (II.54(d), the pressure).

    For `φ` keeping the size, the fibre of an image of size `n` lies in the derivations of size `n`,
    so size stratum by size stratum `S^φ_n(β) ≤ S_n(β)` at `β ∈ (0, 1]` and `≥` at `β ≥ 1`: the image pressure
    is at most `𝒫(β)` up to order one and at least it beyond. `size` reads an image's size; when
    given, every enumerated derivation is checked to keep it (else `InvalidArgument`); without it
    the caller promises that `φ` keeps the size.
    """
    beta = common.real(beta, "beta")
    if not beta > 0.0:
        raise InvalidArgument(f"the order is a positive real, got {beta}")
    if not callable(phi):
        raise WrongType(f"phi is a function of a derivation, got {phi!r}")
    if not (size is None or callable(size)):
        raise WrongType(f"size is a function of an image, got {size!r}")
    horizon = _horizon(horizon)
    images: list[dict[Hashable, list[float]]] = [defaultdict(list) for _ in range(horizon)]
    for d, log_prob, n in _enumerated(priced, horizon, start, common.log_output(priced)):
        y = phi(d)
        if size is not None and size(y) != n:
            raise InvalidArgument(f"phi does not keep the size: an image of a derivation of size {n} "
                                  f"has size {size(y)}")
        images[n - 1][y].append(log_prob)
    log_strata = [_log_total([beta * _log_total(logs) for logs in layer.values()]) if layer else -math.inf
                  for layer in images]
    derivation = [math.fsum(math.exp(beta * x) for logs in layer.values() for x in logs) for layer in images]
    nonempty = [n for n in range(1, horizon + 1) if images[n - 1]]
    rate = log_strata[nonempty[-1] - 1] / nonempty[-1] if nonempty else -math.inf
    return ImagePressure(tuple(map(math.exp, log_strata)), tuple(derivation), rate, pressure(priced, beta, start=start))
