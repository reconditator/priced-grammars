"""CHART: share vectors, the chart's read-off, and IMPORT's test.

- A *share vector* has `m_p > 0` and `Σ_{p∈R} m_p = n_R` at every rule (I.D6). It is
  accepted as `None` (equal shares), `{rule: [m…]}`, `{(rule, i): m}` (rules not named keep equal
  shares; a rule named must be given whole) or an array over productions.
- The *chart* at a charge `γ` (I.D12) prices a share vector to its law and reads the share vector off
  a safe law; reading off (`read_off`) sends a proper, strictly positive law `Q` with
  `ρ(M_Q) < 1` to `m_p = n_R Q(p|R) Γ̄^γ_Q(p) / Γ̄^γ_Q(R)`, where `Γ̄^γ_Q` solves `Γ̄^γ_Q = d + M_Q Γ̄^γ_Q` with
  `d(R) = Σ_p Q(p|R) γ(p)` and `Γ̄^γ_Q(p) = γ(p) + Σ_S c_p(S) Γ̄^γ_Q(S)` (I.D11). Subcriticality is decided
  by I.20(a)'s test alone: one linear solve of `(I − M_Q) z = 1` and a sign check `z ≥ 1`. `z` is
  the expected size from each rule.
- IMPORT (G51; I.27, I.35, I.D16) reads a SAFE table exactly: a proper law (or a weight file
  read through its row-normalised rows) that is subcritical with every visited rule finishing, on its
  preconditioned support; or a weighted grammar read through its named law when that has
  finite expected size and no dead rule. Any other table is refused (`NOT_SAFE`): the core never accepts an
  improper grammar. The message says to recast it first (`size_tilted.recast`, I.38: the rows of its
  size-tilted reading at a size target, which IMPORT then reads exactly) or to draw within a window at its
  own odds (`Drawer.window_own_odds`), which installs nothing. RECAST reads the finishing probabilities
  below (the law conditioned on finishing is its `x = 1` reading of a supercritical law).
- The finishing probabilities are the least solution of `q = F(q)` (I.31), found component by
  component bottom-up by Newton's method from `q = 0`, which rises monotonically to it. The iteration
  runs in the failure probabilities `e = 1 − q`, evaluated with `log1p`/`expm1`, so a `q` within
  `1e-10` of one keeps its digits. The residual of the system is reported, never a reason to refuse.
  This is the one least solution not read from `systems.log_least_solution`: that engine keeps `ln q`
  to a relative `1e-14`, so `e` only to an absolute `1e-14` — at `e ≈ 4e-8` it is off by more than
  `e` itself (`tests/test_systems.py::test_complement_form_keeps_the_digits_near_one`).
- The law is never installed: the result is a share vector, and the pricing output reproduces the
  law. The import reports how closely (`ImportReport.residual`): a law whose rows sum to one only
  within `ROW_TOLERANCE` is read as given, and the pricing output differs from it by that much.

## Implements
I.D6 (share vectors); I.D12, G8 (the read-off); IMPORT, G51 (I.27; I.35 for a weighted grammar); I.D16 (the readings); I.20;
I.22 (the chart of the cut skeleton at a frozen charge).

## Scope
Floating point. A row of a law sums to one within `ROW_TOLERANCE`. The exact import's sign check also
requires the expected size of every component's own walk to stay below `SIZE_LIMIT` (about `4.5e12`), and
is certified under outward rounding (`linear.certified_expected_size`); a law past that limit, or that nothing
places on either side of one (`phases.phase`), is `Undecided`, with its measured spectral radius. Import at a
component-supplied charge reads the law through the chart of the cut skeleton at the frozen charge
(`read_off(..., cut=True)`, I.22; `priced.import_probabilities` does it).
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from . import graph, size_tilted
from .certify import SUBNORMAL, U, certify_radius, down, mulvec_bounds, ratio_up, up
from .dial import component_radii, component_radius
from .errors import GrammarError, InvalidArgument, Refused, Undecided, UnknownName, WrongType
from .finishing import (  # noqa: F401  (I.31, re-exported: `chart.failure_probabilities`, ...)
    _support_depth,
    conditioned_law,
    failure_probabilities,
    finishing_probabilities,
    finishing_residual,
    log_conditioned_law,
)
from .grammar import Grammar
from .linear import diagonal_blocks
from .maps import float_array
from .systems import (
    SIZE_LIMIT,
    blocks,
    component_sizes,
    expected_size,
    expected_size_unchecked,
    log_row_sum,
    mean_matrix,
    resolvent_solve,
)

ROW_TOLERANCE = 1e-9  # a row of a law, or of a share vector over its count, sums to one within this


READINGS = ("law", "frequencies", "weights")  # I.D16: a proper law; a weight file (row-normalised); a weighted grammar
NOT_SAFE = (
    "the table is not a subcritical grammar (critical, supercritical, a rule it visits cannot finish, or a weighted "
    "grammar of infinite expected size): IMPORT reads safe tables only, exactly. Call scfg.recast(grammar, table) "
    "first — it returns the rows of the size-tilted reading at a size target, with a report of what changed — and "
    "import those rows; or draw within a window at your own odds without installing anything: "
    "scfg.Drawer.window_own_odds(grammar, table, a, b)")


@dataclass(frozen=True)
class ImportReport:
    """What IMPORT did: the exact import of a safe table (I.27; a weighted grammar's named law, I.35).

    `reading` names the input's reading (I.D16: "law", "frequencies" — a weight file, row-normalised —
    or "weights" — a weighted grammar, read as its named law); `expected_size` the expected size from the
    start; `spectral_radius` the law's; `masked` the productions of zero weight (not in the support),
    `pruned` the rules the start never visits. `residual` is the reproduction residual
    `max_p |P(p|R) − Q(p|R)|` of the pricing output; `row_error` how far the read rows are from summing to
    one; `share_error` a certified bound on the relative error of the imported shares (`share_error_bound`;
    `inf` when no certificate checks). A table that is not safe is recast first (`size_tilted.recast`).
    """

    reading: str
    expected_size: float
    spectral_radius: float
    masked: tuple[tuple[str, int], ...]
    pruned: tuple[str, ...]
    residual: float = 0.0
    row_error: float = 0.0
    share_error: float = float("nan")


# -- per-production inputs ------------------------------------------------------------------------


def per_production(
    grammar: Grammar, values: Any, what: str, whole_rows: bool = True
) -> np.ndarray:
    """Read `{rule: [v…]}`, `{(rule, i): v}` or an array into one value per production.

    Productions a mapping does not name are NaN; a NaN that is given is refused, so the two are never
    confused. With `whole_rows`, a rule named in the `(rule, i)` form must have all its productions. `what`
    names the input in messages ("shares", "law", "recharge"). The array returned is the caller's to keep.
    """
    out = np.full(len(grammar.productions), np.nan)
    if not isinstance(values, Mapping):
        array = float_array(values, what)
        if array.shape != out.shape:
            raise GrammarError(f"{what}: expected {len(out)} values, one per production")
        for k in np.flatnonzero(np.isnan(array))[:1]:
            raise _not_a_number(what, grammar.productions[k].key)
        return array
    for key, v in values.items():
        if isinstance(key, tuple):
            if key not in grammar.production_positions:
                raise UnknownName(key, grammar.production_positions, f"production in {what}")
            out[grammar.production_positions[key]] = v = _number(v, f"{what}: the value of production {key}")
            if math.isnan(v):
                raise _not_a_number(what, key)
        else:
            row = float_array(v, f"{what}: the row of rule {key!r}")
            positions = [grammar.production_positions[p.key] for p in grammar.rule(key)]
            if row.shape != (len(positions),):
                raise GrammarError(
                    f"{what}: rule {key!r} has {len(positions)} productions, got {row.size} values"
                )
            for i in np.flatnonzero(np.isnan(row))[:1]:
                raise _not_a_number(what, (key, int(i)))
            out[positions] = row
    if whole_rows:
        _check_whole_rows(grammar, out, what)
    return out


def _number(value: Any, what: str) -> float:
    try:
        return float(value)
    except (TypeError, ValueError, OverflowError) as err:
        raise WrongType(f"{what}: expected a number, got {value!r}") from err


def _not_a_number(what: str, key: tuple[str, int]) -> InvalidArgument:
    return InvalidArgument(f"{what}: the value of production {key} is NaN, not a number (leave a rule out of a "
                           "mapping to give it no value)")


def per_rule(grammar: Grammar, values: Any, what: str, positive: bool = True) -> np.ndarray:
    """Read `{rule: v}` (naming every rule; a `NamedArray` is one) or an array in rule order into one
    value per rule, a new array. With `positive`, every value must be positive and finite; a NaN is refused
    either way. `what` names the input in messages ("solved charges", "targets", "an export vector")."""
    if isinstance(values, Mapping):
        missing = [r for r in grammar.rules if r not in values]
        if missing:
            raise InvalidArgument(f"{what}: give a value for every rule; missing {missing}")
        for name in values:
            grammar.rule_index(name)
        out = np.array([_number(values[r], f"{what}: the value of rule {r!r}") for r in grammar.rules])
    else:
        out = float_array(values, what)
        if out.shape != (len(grammar.rules),):
            raise InvalidArgument(f"{what}: expected {len(grammar.rules)} values, one per rule")
    for k in np.flatnonzero(np.isnan(out))[:1]:
        raise InvalidArgument(f"{what}: the value of rule {grammar.rules[k]!r} is NaN, not a number")
    if positive and not np.all(np.isfinite(out) & (out > 0)):
        raise InvalidArgument(f"{what}: every value must be positive and finite, got {out}")
    return out


def _check_whole_rows(grammar: Grammar, out: np.ndarray, what: str) -> None:
    r = grammar.prod_rule
    missing = np.bincount(r, np.isnan(out), minlength=len(grammar.rules))
    partial = np.flatnonzero((missing > 0) & (missing < grammar.n))
    if partial.size:
        k = int(partial[0])
        row = out[r == k]
        listing = ", ".join(str(i) for i in np.flatnonzero(np.isnan(row)))
        raise GrammarError(
            f"{what}: give all {row.size} productions of {grammar.rules[k]!r} or none; missing index {listing}"
        )


def shares_array(grammar: Grammar, shares: Any) -> np.ndarray:
    """A validated share vector: positive, `Σ_{p∈R} m_p = n_R` at every rule (rows not given: equal).

    A row that sums to `n_R` within 1e-9 is rescaled to sum exactly.
    """
    if shares is None:
        return np.ones(len(grammar.productions))
    m = per_production(grammar, shares, "shares")
    m[np.isnan(m)] = 1.0
    r, n = grammar.prod_rule, grammar.n
    bad = np.bincount(r, ~(np.isfinite(m) & (m > 0)), minlength=len(n)) > 0
    total = np.bincount(r, np.where(np.isfinite(m), m, 0.0), minlength=len(n))
    off = ~bad & (np.abs(total - n) > ROW_TOLERANCE * n)
    if (bad | off).any():  # the first rule in order with a fault, named with its row
        k = int(np.flatnonzero(bad | off)[0])
        row = m[r == k]
        if bad[k]:
            raise GrammarError(f"shares of rule {grammar.rules[k]!r} must be positive: {row}; to forbid a production, mask it (`mask`)")
        raise GrammarError(f"shares of rule {grammar.rules[k]!r} sum to {row.sum()}, not n_R = {n[k]}")
    return m * (n / total)[r]


def log_shares_array(grammar: Grammar, log_shares: Any) -> np.ndarray:
    """A share vector given by its logarithms, validated and rescaled in logs: finite at every
    production (`m_p > 0`), `ln Σ_{p∈R} e^{ln m_p} = ln n_R` within the row tolerance at every rule.
    A share far below the smallest double is a finite logarithm here."""
    log_m = np.array(log_shares, dtype=float)
    if log_m.shape != (len(grammar.productions),):
        raise GrammarError(f"log shares: expected {len(grammar.productions)} values, one per production")
    r, n = grammar.prod_rule, grammar.n
    bad = np.bincount(r, ~np.isfinite(log_m), minlength=len(n)) > 0
    total = log_row_sum(np.where(np.isfinite(log_m), log_m, -np.inf), r, len(n))
    off = ~bad & (np.abs(np.expm1(total - np.log(n))) > ROW_TOLERANCE)
    if (bad | off).any():
        k = int(np.flatnonzero(bad | off)[0])
        if bad[k]:
            raise GrammarError(f"shares of rule {grammar.rules[k]!r} must be positive (finite logs): "
                               f"{log_m[r == k]}; to forbid a production, mask it (`mask`)")
        raise GrammarError(f"shares of rule {grammar.rules[k]!r} sum to {np.exp(total[k])}, not n_R = {n[k]}")
    return log_m + (np.log(n) - total)[r]


# -- laws at IMPORT's test ------------------------------------------------------------------------


def expected_charge_of_law(M, d: np.ndarray, parts: list[np.ndarray] | None = None) -> np.ndarray | None:
    """`Γ̄^γ_Q = Σ_k M^k d`, the solution of `(I − M) Γ̄^γ_Q = d`; None when the sign check fails (I.20(a), I.D11).

    `parts`: the condensation blocks of `M` (`systems.blocks`), solved component by component.
    (`mean_matrix`, `spectral_radius`, `expected_size` and `SIZE_LIMIT` live in `systems`.)
    """
    if expected_size(M, parts) is None:
        return None
    return resolvent_solve(M, d, parts=parts)


def read_off(grammar: Grammar, Q: np.ndarray, gamma: np.ndarray, cut: bool = False) -> np.ndarray:
    """`m_p = n_R Q(p|R) Γ̄^γ_Q(p) / Γ̄^γ_Q(R)` for a strictly positive proper law with `ρ(M_Q) < 1` (I.D12).

    The denominator is read as the row's own total `Σ_{q∈R} Q(q|R) Γ̄^γ_Q(q)`, which equals `Γ̄^γ_Q(R)`
    exactly at the solution of `Γ̄^γ_Q = d + M_Q Γ̄^γ_Q`: so every row sums to `n_R` up to rounding even where
    that solve carries the conditioning of a law near critical (`1/(1 − ρ)` times the rounding; a
    maximum-entropy law near its abscissa of convergence), and the pricing at the result is checked against the law by
    the caller.

    With `cut`, the chart of the cut skeleton at `gamma` (I.22, a frozen component-supplied charge):
    `Γ̄^γ_Q` is the expected charge of the piece, `Γ̄^γ_Q = d + M^cut Γ̄^γ_Q`, and `Γ̄^γ_Q(p) = γ(p) + Σ_{S∈C(R)}
    c_p(S) Γ̄^γ_Q(S)`; the share vector it returns prices `Q` as the cut law of a cut pricing (II.D13).
    """
    law_expected_charge = _law_expected_charge(grammar, Q, gamma, cut)
    r = grammar.prod_rule
    # Q(p|R) Γ̄^γ_Q(p): sums to Γ̄^γ_Q(R) over the row
    work = Q * (gamma + grammar.references(cut) @ law_expected_charge)
    return grammar.n[r] * work / np.bincount(r, work, minlength=len(grammar.rules))[r]


def _law_expected_charge(grammar: Grammar, Q: np.ndarray, gamma: np.ndarray, cut: bool) -> np.ndarray:
    """`Γ̄^γ_Q`, refused with the reason when the law is not subcritical (`read_off`)."""
    M, parts = mean_matrix(grammar, Q, sparse=True), blocks(grammar)
    try:
        d = np.bincount(grammar.prod_rule, Q * gamma, minlength=len(grammar.rules))
        expected_charge = expected_charge_of_law(M, d, parts)
    except Undecided as err:
        rho = float(component_radii(grammar, Q).max(initial=0.0))
        raise Undecided(_undecided(rho, "", err), err.certificate, rho) from err
    if expected_charge is None:
        rho = float(component_radii(grammar, Q).max(initial=0.0))
        raise Refused(_not_subcritical(M, rho, "", parts), rho)
    if cut:  # ρ(M^cut) ≤ ρ(M) < 1: the cut's blocks are M's diagonal blocks (I.22)
        M = mean_matrix(grammar, Q, cut=True, sparse=True)
        expected_charge = resolvent_solve(M, d, parts=parts)
    # one step of iterative refinement: near critical the solve carries 1/(1 − ρ) times the rounding
    # (a residual of 1e-8 at ρ = 1 − 7e-9 on java.json's maximum-entropy law); one more solve on the
    # residual brings it back to the rounding (1e-16), and the shares with it
    return expected_charge + resolvent_solve(M, d - (expected_charge - M @ expected_charge), parts=parts)


def share_error_bound(grammar: Grammar, Q: np.ndarray, gamma: np.ndarray, cut: bool = False,
                      expected_charge: np.ndarray | None = None) -> float:
    """A certified bound on the relative error of the shares `read_off` reads off a law.

    III.7(v), the linear certificate: for `M ≥ 0`, `d ≥ 0` with `ρ(M) < 1`, the exact `Γ̄^γ_Q = (I − M)^{-1} d`
    and any computed `x` differ by the Neumann solve of the residual, `Γ̄^γ_Q − x = (I − M)^{-1}(d + Mx − x)`.
    With a checked `u > 0`, `M u ≤ c u`, `c < 1` (`certify.certify_radius`, `x` itself the first
    candidate: `M x = x − d` up to the residual) and `|d + Mx − x| ≤ η u` under outward rounding,
    `|Γ̄^γ_Q − x| ≤ η u/(1 − c) =: δΓ̄^γ_Q` (`(I − M)^{-1} u ≤ u/(1 − c)`).
    The shares `m_p = n_R Q_p Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` are read as `n_R Q_p γ_x(p)/t_R` (`γ_x = γ + C x`, `t_R = Σ_q Q_q γ_x(q) = x_R − res_R`), so
    `m̃_p/m_p = (γ_x/Γ̄(·))(Γ̄^γ_Q/t)` with `|γ_x − Γ̄(·)| ≤ C δΓ̄^γ_Q` and `|Γ̄^γ_Q − t| ≤ δΓ̄^γ_Q + |res|`:
    the bound returned is the largest `|m̃_p/m_p − 1|` those allow (`inf` when no certificate checks). The shares themselves
    are not changed."""
    Q = np.asarray(Q, dtype=float)
    if expected_charge is None:
        expected_charge = _law_expected_charge(grammar, Q, gamma, cut)
    r = grammar.prod_rule
    M = mean_matrix(grammar, Q, cut=cut, sparse=True)
    d = np.bincount(r, Q * gamma, minlength=len(grammar.rules))
    lo, hi = mulvec_bounds(sp.csr_matrix(M), expected_charge)
    with np.errstate(invalid="ignore", over="ignore"):
        slack = 4 * U * (expected_charge + d + hi) + 4 * SUBNORMAL
        res = np.maximum(np.abs(expected_charge - d - lo), np.abs(expected_charge - d - hi)) + slack
    cert = certify_radius(M, parts=blocks(grammar), candidates=(expected_charge,))
    if not cert.finite or cert.blocks is not None:
        return float("inf")
    u, c = cert.vector, cert.bound
    eta = float(np.max(ratio_up(res, u)))
    err_expected_charge = up(eta * u / down(1.0 - c))
    refs = grammar.references(cut)
    with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
        prod_expected_charge = gamma + refs @ expected_charge
        err_prod_expected_charge = up(refs @ err_expected_charge + 4 * U * prod_expected_charge)
        a = up(err_prod_expected_charge / prod_expected_charge)
        t = np.maximum(expected_charge - res, 0.0)
        e = up((err_expected_charge + 2 * res) / t)[r]
        bound = np.maximum((1 + e) / (1 - a) - 1, 1 - (1 - e) / (1 + a))
    bound = np.where(Q > 0, bound, 0.0)
    return float(np.max(np.where(np.isfinite(bound) & (a < 1), bound, np.inf), initial=0.0))


def log_read_off(grammar: Grammar, log_Q: np.ndarray, gamma: np.ndarray, cut: bool = False) -> np.ndarray:
    """`ln m_p = ln n_R + ln Q(p|R) + ln Γ̄^γ_Q(p) − ln Γ̄^γ_Q(R)`: the chart's read-off of a law given by its
    logarithms (I.D12; `cut` as in `read_off`), returned as log-shares.

    `Γ̄^γ_Q(R)` and `Γ̄^γ_Q(p)` are read from the float view of the law: an entry below the smallest double adds
    less to them than the floats can show. Its share keeps every digit in logs, so a law whose
    probabilities span more than the range of a double is read on its whole support.
    """
    log_Q = np.asarray(log_Q, dtype=float)
    with np.errstate(under="ignore"):
        Q = np.exp(log_Q)
    law_expected_charge = _law_expected_charge(grammar, Q, gamma, cut)
    r = grammar.prod_rule
    log_work = log_Q + np.log(gamma + grammar.references(cut) @ law_expected_charge)  # Σ over the row is ln Γ̄^γ_Q(R)
    return np.log(grammar.n[r]) + log_work - log_row_sum(log_work, r, len(grammar.rules))[r]


def import_law(
    grammar: Grammar, probs: Any, reading: str = "law"
) -> tuple[Grammar, np.ndarray, ImportReport, np.ndarray]:
    """IMPORT (I.27; I.35, I.D16): the exact import of a safe table, on its preconditioned support.

    `probs` is read as `reading` says (I.D16): "law" — a proper law's rows; "frequencies" — a weight file,
    its rows normalised; "weights" — a weighted grammar whose weights multiply along a derivation, read
    through its named law. The table must be SAFE: a subcritical law whose every visited rule finishes, or
    a weighted grammar whose named law has finite expected size and no dead rule. Any other table is
    refused (`NOT_SAFE`), and one too close to critical for the floats is `Undecided`: the core never accepts an
    improper grammar. The caller recasts it first
    (`size_tilted.recast`: the rows of its size-tilted reading at a size target, imported exactly here) or
    draws within a window at its own odds (`Drawer.window_own_odds`), which installs nothing.

    Returns `(G_Q, kept, report, law)`: the grammar on the support, the positions of its productions in
    `grammar`, the report (its `residual` and `share_error` are filled in by the caller that prices), and
    the law on the support, which the pricing output must reproduce (`priced.import_probabilities`).
    """
    if reading not in READINGS:
        raise InvalidArgument(f"reading must be one of {READINGS}, got {reading!r}")
    omega = _table(grammar, probs, reading)
    if reading != "weights":
        if _exact_size(grammar, omega) is None:
            raise _import_refusal(grammar, omega)
        support = size_tilted.live_support(grammar, omega)
        law = omega[support.kept]
    else:
        support = size_tilted.live_support(grammar, omega)
        if support.dead:
            raise Refused(NOT_SAFE)
        if size_tilted.expected_size(support, 1.0) is None:
            raise _weights_refusal(support)
        law = size_tilted.handed_back(grammar, support, size_tilted.tilted_rows(support, 1.0))
    G, kept = support.grammar, support.kept
    M, parts = mean_matrix(G, law, sparse=True), blocks(G)
    rho = float(component_radii(G, law).max(initial=0.0))
    sizes = expected_size(M, parts)
    if sizes is None:  # checked above; defensive
        raise Refused(NOT_SAFE, rho)
    report = ImportReport(reading, float(sizes[G.start_index]), rho, support.dropped, support.pruned,
                          row_error=_row_error(G, law))
    return G, kept, report, law


def _finite_size(grammar: Grammar, Q: np.ndarray) -> bool | None:
    """Whether a proper law's expected size is finite (`phases.phase`); None where that is not settled."""
    from .phases import phase  # same rank as this module (ARCHITECTURE §3): imported here

    try:
        return phase(grammar, Q).expected_size_finite
    except Undecided:
        return None


def _import_refusal(grammar: Grammar, Q: np.ndarray) -> Refused:
    """Why IMPORT does not read a proper law that fails its test: `NOT_SAFE` where the law's expected size is infinite for
    certain (`phases.phase`), else `Undecided`: too close to critical for the floats."""
    rho, finite = _measured_radius(grammar, Q), _finite_size(grammar, Q)
    if finite is False:
        return Refused(NOT_SAFE, rho)
    what = ("the law is subcritical, but too close to critical for double precision to read its share vector" if finite
            else "the floats cannot tell whether the law is subcritical")
    return Undecided(f"{what} (spectral radius {'not settled' if rho is None else f'{rho:.17g}'}; the floats resolve "
                     f"expected sizes up to about {SIZE_LIMIT:.2g}): IMPORT reads a law exactly or not at all. Import a law further from critical "
                     "(scfg.recast(grammar, table, target=L) returns the rows of one near this law, of expected size L), "
                     "or draw at these odds without installing anything: scfg.Drawer.window_own_odds(grammar, table, a, b)",
                     None, rho)


def _weights_refusal(support: size_tilted.LiveSupport) -> Refused:
    """Why IMPORT does not read a weighted grammar in which every visited rule finishes: `NOT_SAFE` where its tree total is
    certified infinite, else `Undecided`."""
    if size_tilted.has_infinite_total(support):
        return Refused(NOT_SAFE)
    return Undecided("the weighted grammar is critical or too close to critical for double precision: the floats cannot "
                     "tell whether its expected size is finite, and IMPORT reads a table exactly or not at all. "
                     "scfg.recast(grammar, table, reading='weights', target=L) returns the rows of its reading of expected "
                     "size L, which import")


def _measured_radius(grammar: Grammar, Q: np.ndarray) -> float | None:
    """The float spectral radius of a law's mean matrix on the rules its support reaches (for a refusal)."""
    try:
        reach = _support_reach(grammar, Q > 0)
        idx = np.flatnonzero(reach)
        M = mean_matrix(grammar, Q, sparse=True)[idx][:, idx]
        return max(component_radius(B) for B in diagonal_blocks(M, blocks(grammar, reach)))
    except Exception:  # a radius is a courtesy of the message, never a reason to fail
        return None


def _exact_size(grammar: Grammar, Q: np.ndarray) -> float | None:
    """The expected size from the start of a proper law `Q` when every rule it visits can finish and its
    sign check passes (I.20(a)): the exact import's case. None otherwise (supercritical, critical, a visited
    rule that cannot finish, or within rounding of critical)."""
    support = Q > 0
    reach = _support_reach(grammar, support)
    if np.any(reach & (_support_depth(grammar, support) < 0)):
        return None
    idx = np.flatnonzero(reach)
    M = mean_matrix(grammar, Q, sparse=True)[idx][:, idx]
    try:
        size = expected_size(M, blocks(grammar, reach))
    except Undecided:
        return None
    if size is None:
        return None
    return float(size[idx.tolist().index(grammar.start_index)])


def _size_past_import(grammar: Grammar, Q: np.ndarray, support: size_tilted.LiveSupport) -> float:
    """The expected size of a proper law that `_exact_size` does not read: `inf` where it is infinite for certain
    (`phases.phase`), a float reading where the law is subcritical for certain, `nan` where neither is settled."""
    finite = _finite_size(grammar, Q)
    if not finite:
        return math.nan if finite is None else math.inf
    G = support.grammar
    size = expected_size_unchecked(mean_matrix(G, Q[support.kept], sparse=True), blocks(G))
    return math.nan if size is None else float(size[G.start_index])


def _subcritical(grammar: Grammar, law: np.ndarray) -> bool:
    """The sign check (I.20(a)) of a law on its own grammar; False when not certified subcritical."""
    try:
        return expected_size(mean_matrix(grammar, law, sparse=True), blocks(grammar)) is not None
    except Undecided:
        return False


def _table(grammar: Grammar, probs: Any, reading: str) -> np.ndarray:
    """The table `ω` as an array over productions, in the reading named (I.D16)."""
    if reading == "law":
        return _proper_law(grammar, probs)
    w = per_production(grammar, probs, "weights")
    reach = _support_reach(grammar, np.nan_to_num(w) > 0)
    r, size = grammar.prod_rule, len(grammar.rules)
    missing = reach & (np.bincount(r, np.isnan(w), minlength=size) > 0)
    bad = np.bincount(r, ~np.isnan(w) & ~(np.isfinite(w) & (w >= 0)), minlength=size) > 0
    if (missing | (reach & bad)).any():
        k = int(np.flatnonzero(missing | (reach & bad))[0])
        if missing[k]:
            raise GrammarError(f"weights: no row for rule {grammar.rules[k]!r}, which the table visits")
        raise GrammarError(f"weights: row of rule {grammar.rules[k]!r} must be finite and >= 0, got {w[r == k]}")
    omega = np.where(reach[r], np.nan_to_num(w), 0.0)
    if reading == "weights":
        return omega
    sums = np.bincount(r, omega, minlength=size)
    return np.where(sums[r] > 0, omega / np.where(sums > 0, sums, 1.0)[r], 0.0)


def _undecided(rho: float, where: str, err: Exception) -> str:
    """Why a law is refused when its subcriticality is undecided (no vector checked under outward
    rounding places it on either side)."""
    return (f"the law is critical or within rounding of critical{where}: no vector certifies its spectral "
            f"radius on either side of one (float estimate {rho:.12g}; {err})")


def _not_subcritical(M, rho: float, where: str, parts: list[np.ndarray] | None = None) -> str:
    """Why a law fails the sign check, in plain words: too close to critical for the floats (a
    component's own expected size past `SIZE_LIMIT`), else supercritical — certified, the sign check
    having returned None only with a checked growth vector (`linear.certified_expected_size`)."""
    z = expected_size_unchecked(M, parts)
    local = component_sizes(M, parts)
    near = (z is not None and local is not None and bool(np.all(np.isfinite(z)) and np.all(z >= 1)
                                                         and np.max(local) > SIZE_LIMIT))
    if near:
        return (f"the law is too close to critical{where} for double precision "
                f"(spectral radius {rho:.12g}, expected size above {SIZE_LIMIT:.2g})")
    return f"the law is supercritical{where} (spectral radius {rho:.12g}, certified above one by a Collatz–Wielandt vector)"


def _row_error(grammar: Grammar, Q: np.ndarray) -> float:
    """`max_R |Σ_p Q(p|R) − 1|` over the rules with a positive row."""
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))
    return float(np.max(np.abs(sums[sums > 0] - 1), initial=0.0))


def _proper_law(grammar: Grammar, probs: Any) -> np.ndarray:
    """The law as an array; rows of rules the support reaches must be given, nonnegative, sum to one.

    A row a mapping leaves out is allowed only at a rule the law never visits from the start.
    """
    Q = per_production(grammar, probs, "law")
    reach = _support_reach(grammar, np.nan_to_num(Q) > 0)
    r, size = grammar.prod_rule, len(grammar.rules)
    missing = reach & (np.bincount(r, np.isnan(Q), minlength=size) > 0)
    sums = np.bincount(r, np.where(np.isnan(Q), 0.0, Q), minlength=size)
    negative = np.bincount(r, np.nan_to_num(Q) < 0, minlength=size) > 0
    wrong = reach & ~missing & (negative | (np.abs(sums - 1) > ROW_TOLERANCE))
    if (missing | wrong).any():  # the first visited rule in order with a fault
        k = int(np.flatnonzero(missing | wrong)[0])
        if missing[k]:
            raise GrammarError(f"law: no row for rule {grammar.rules[k]!r}, which the law visits")
        raise GrammarError(f"law: row of rule {grammar.rules[k]!r} must be >= 0 and sum to 1, got {Q[r == k]}")
    return np.where(reach[r], np.nan_to_num(Q), 0.0)


def _support_reach(grammar: Grammar, support: np.ndarray) -> np.ndarray:
    """The rules the start reaches through productions of the support."""
    keep = np.flatnonzero(support)
    return graph.reachable(grammar.C_sparse[keep], grammar.prod_rule[keep], len(grammar.rules),
                           grammar.start_index)
