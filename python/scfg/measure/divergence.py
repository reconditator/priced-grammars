"""The divergence between two pricings on one skeleton, the surprisal shift, and Rényi divergences.

Two priced grammars `P` (triple `(m, Γ̄, Γ̄(·))`) and `Q` (triple `(m′, Γ̄′, Γ̄′(·))`) on one skeleton, any
charges, any shares. The surprisal shift of a derivation is the statistic at
`lr_p = ln(P(p|R)/Q(p|R)) = ln(m_p Γ̄(R) Γ̄′(p) / (m′_p Γ̄′(R) Γ̄(p)))` (II.D14), and

    KL_R(P ‖ Q) = ln(Γ̄(R)/Γ̄′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln Γ̄′(·) − ln Γ̄(·)⟩_R      (II.28(a)),
    KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R(P ‖ Q),

the averages under `P(·|R)`. The two-law powered sums `Z^{(α)}(R) = Σ_τ P(τ)^α Q(τ)^{1−α}` are the least
solution of `Z^{(α)}(R) = Σ_p P(p|R)^α Q(p|R)^{1−α} Π_S Z^{(α)}(S)^{c_p(S)}` (II.28(c)), and the Rényi
divergence of order `α ≠ 1` is `D_α(P ‖ Q) = ln Z^{(α)}(s)/(α − 1)` where `Z^{(α)}(s)` is finite.

The divergence order `α_c = sup{α ≥ 1 : Z^{(α)}(s) < ∞}` is found by doubling and bisection on the
verdict finite/infinite of `Z^{(α)}(s)` (finite below `α_c`, infinite above, II.28(c)). Its radius bound
is `min_C α_C` over the reachable cyclic components, `α_C = sup{α ≥ 1 : ρ(M^{(α)}|C) ≤ 1}` with the
two-law mean matrix `M^{(α)}(R, S) = Σ_p P(p|R)^α Q(p|R)^{1−α} c_p(S)`; `α ↦ ln ρ(M^{(α)}|C)` is
convex and negative at `α = 1` (II.33(c)), so its crossing of zero is bracketed by doubling. Both
searches bisect on CERTIFIED verdicts, each a certificate checked under outward rounding: `Z^{(α)}(s)` finite or infinite by `systems.log_least_solution`
(a checked supersolution or growth vector), `ρ(M^{(α)}|C) > 1` by a checked Collatz–Wielandt vector
(`certify.certify_radius`, compared in logs); an undecided probe is stepped around (`certify.bisect_convergence`).

**Enclosures (II.44(e)).** `divergence_bracket(p, q)` encloses `KL_s(P ‖ Q)` with one of the two laws
read through its solve's checked bracket (`bracket.row_bounds`) and the other's rows taken as stored:
- `bracketed="first"` (the bracketed law drawing): per production `P ln P − P ln Q` between
  `−negMulLogHi(P_lo, P_hi) − P_lo ln Q` and `−negMulLogLo(P_lo, P_hi) − P_hi ln Q` (`Q` strictly
  positive), weighted by the visitation enclosure of `P` (II.44(a));
- `bracketed="second"` (the bracketed law as the reference, `Q` now read through its bracket):
  per production `P ln P − P ln Q` between `P ln P − P ln Q_hi` and `P ln P − P ln Q_lo`, weighted by
  the drawing law's own visitation, enclosed by the affine checks at its stored rows rounded outward.
  `ln Q_lo` must be finite: refused when `q`'s lower bracket end `Γ̄^lo` is not positive (or a lower row
  bound is zero) where `P` goes.

## Implements
G61 (the divergence between two pricings, the first instrument for any change): II.D14 (the mask case included),
II.28(a)–(c), II.33(b), (c); II.44(e), (f) (the divergence under a bracket in both slots; Lean
`treeDivergence_bracket_rows_total`, `treeDivergence_ref_bracket_enclosure` and their cut forms). The
visit-weighted form of II.28(a) is Lean
`PricedGrammars.LawVisitation.treeDivergence_eq_sum_visits_rowKL`; the two-law powered system of
II.28(c) is `PricedGrammars.TreeSystem.twoLawPoweredSum_eq_treeTotal`.

**The mask case (II.D14, II.28 "the mask case included").** `P` may be the pricing of an admissible
mask of `Q`'s skeleton: priced on the mask's restriction, read on the full skeleton with zeros on the
masked productions. The restriction is recognised from the two grammars (`common.two_pricings`:
rules and production bodies, survivors in order), and every system is solved on it, where `P` is
positive: `KL_R` and `lr` run over the productions `P` uses (`0 ln 0 = 0`), the visitation is `P`'s own
(zero on the rules the mask cuts off), `Z^{(α)}` sums over the derivations `P` reaches at every `α ≥ 0`
(`Z_0(s)` the `Q`-mass of those, `≤ 1`), and the divergence orders read the components through the
productions `P` uses (II.33). Rule-indexed results are on the full skeleton: `Z^{(α)} = 0` at a pruned
rule, `nan` for its row divergence (no `P` row), and a pruned start is refused. `KL_s(P ‖ Q)` is
finite. The other way round, `divergence(Q_full, P_mask)` is `+inf` exactly when `Q` visits from
the start a rule where the mask pricing has a zero (elementary — a derivation through a zeroed
production has positive `Q`-weight and zero mask weight — and not a Lean statement: the statements above
and `TreeTail.treeDivergenceTop_eq_top_iff` take the second law strictly positive); the chapter states nothing else with a mask
pricing second, so the remaining measurements refuse it (II.D14: the second pricing is strictly positive).

## Scope
Both pricings on one skeleton, or the first a mask pricing of the second's (above). A mask of a mask
is a mask of the original and is recognised as such; other structure changes are not read here.
`divergence_bracket` reads both pricings on one skeleton only (no mask case), and the law that is not
bracketed is read as its stored rows (`exp` of its log rows), not enclosed itself.
A cut pricing's cut law is not built here.
Orders `α ≥ 0`. A divergence order or a radius order beyond
`MAX_ORDER` is reported as `inf`.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np
import scipy.sparse as sp

from .. import bracket
from ..certify import ENTRY_ERROR, U, bisect_convergence, certify_radius, decided
from ..errors import InvalidArgument, Refused, Undecided
from ..grammar import NamedArray
from ..systems import log_least_solution, visitation
from . import common
from .moments import statistic_variance

MAX_ORDER = 2.0**20
TOLERANCE = 1e-10


def row_divergence(p: Any, q: Any) -> NamedArray:
    """`KL_R(P ‖ Q) = ln(Γ̄(R)/Γ̄′(R)) + ⟨ln m − ln m′⟩_R + ⟨ln Γ̄′(·) − ln Γ̄(·)⟩_R` (II.28(a)).

    How many nats per visit to `R` a choice under `P` costs in `Q`'s code beyond `P`'s own. In the mask
    case (`p` a mask pricing, II.D14) the average runs over the productions `P` uses and the map is on
    the full skeleton, `nan` at a rule the mask pruned (`P` has no row there). With the arguments the
    other way round (`q` the mask pricing) it is `+inf` at every rule where `Q` has a zero.
    """
    reverse = _reverse_rows(p, q)
    if reverse is not None:
        return p.grammar.rule_map(reverse)
    pair = common.two_pricings(p, q)
    return pair.full.rule_map(pair.lift(_frame_rows(pair), math.nan))


def divergence(p: Any, q: Any, start: str | None = None) -> float:
    """`KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R(P ‖ Q)` (II.28(a), G61): finite, `≥ 0`, zero iff the rows agree.

    The row divergences weighted by how often a derivation under `P` visits each rule. The direction:
    `p` is the law the derivations are drawn from, `q` the law that codes them, so the value is
    `𝔼_{τ~p}[ln p(τ)/q(τ)]` in nats; `divergence(p, q)` and `divergence(q, p)` differ in general.

    The mask case (II.D14): `p` may be the pricing of an admissible mask of `q`'s skeleton; the value is
    then finite, the visits and row divergences read on the productions `P` uses (`0 ln 0 = 0`). The
    other way round (`q` the mask pricing, `p` strictly positive on the full skeleton) it is `+inf`
    exactly when `p` visits from `start` a rule where `q` has a zero (a masked production, a pruned
    rule): `p` then gives positive mass to derivations `q` cannot draw.

    Lean: `PricedGrammars.LawVisitation.treeDivergence_eq_sum_visits_rowKL` (the additive instance of
    `PricedGrammars.LawVisitation.statMean_eq_sum_visits` at the log-ratio statistic: `p` proper and
    subcritical, `q` strictly positive, so the forward mask case is covered), with the code-length form
    `PricedGrammars.LawVisitation.treeDivergence_eq_sum_visits_codeLength`. The reverse mask case
    (`+inf`) is not read through these.
    """
    reverse = _reverse_rows(p, q)
    if reverse is not None:
        g = p.grammar
        v = visitation(g, common.output(p), common.start_index(g, start))
        visited = v > 0
        if np.any(np.isinf(reverse[visited])):
            return math.inf
        return float(v[visited] @ reverse[visited])
    pair = common.two_pricings(p, q)
    v = visitation(pair.grammar, common.output(pair.frame), pair.start(start))
    return float(v @ _frame_rows(pair))


def divergence_bracket(p: Any, q: Any, start: str | None = None, bracketed: str = "first") -> tuple[float, float]:
    """`(lower, upper)` around `KL_s(P ‖ Q)` (II.28(a), II.44(e)), `p` the law the derivations are drawn
    from and `q` the law that codes them, as in `divergence`.

    `bracketed="first"`: `P` is read through its solve's checked bracket (the exact pricing output of
    `p`), `Q` as its stored rows, which must be strictly positive. `bracketed="second"`: `Q` is read
    through its bracket and `P` as its stored rows; refused (`Refused`) when `q`'s lower bracket end is
    not positive where `P` goes. Raises `Undecided` when a check fails.
    """
    common.same_skeleton(p, q)
    g = p.grammar
    s = common.start_index(g, start)
    if bracketed == "first":
        log_q = common.log_output(q)
        if not np.all(np.isfinite(log_q)):
            raise InvalidArgument("the coding law must be strictly positive (II.28(a))")
        return bracket.visit_weighted(p, bracket.DrawingDivergence(log_q), s)
    if bracketed != "second":
        raise InvalidArgument(f"bracketed is 'first' or 'second', got {bracketed!r}")
    rows = bracket.row_bounds(q)
    sol = q.solution
    with np.errstate(divide="ignore"):
        lower_end = (sol.log_solved_charge_lo if q.cut and sol.log_solved_charge_lo is not None
                     else np.log(np.maximum(sol.solved_charge_lo, 0.0)))
    lp = common.log_output(p)
    if not (np.all(np.isfinite(lower_end)) and np.all(np.isfinite(rows.log_lo[np.isfinite(lp)]))):
        raise Refused("the reference law's lower bracket end is not positive (a lower row bound is zero), so "
                      "ln P_lo carries no information: the reference-slot enclosure needs Γ̄^lo > 0 (II.44(e))")
    return bracket.visit_weighted(q, bracket.ReferenceDivergence(lp), s,
                                  visits=bracket.law_visits_bounds(g, lp, s))


def surprisal_shift(p: Any, q: Any, derivation: Any) -> float:
    """`s_Q(τ) − s_P(τ) = Σ_{u∈τ} lr_{p_u}` (II.D14): the extra code length of `τ` in `Q`'s code.

    Its mean under `P` is `KL_s(P ‖ Q)` (II.28(b)). In the mask case the derivation is one `P` can draw
    (of the restriction, or of the full skeleton using only kept productions).
    """
    pair = common.two_pricings(p, q)
    at = pair.node_positions(derivation)
    return float(np.sum(pair.log_P[at]) - np.sum(pair.log_Q[at]))


def surprisal_shift_variance(p: Any, q: Any, start: str | None = None) -> float:
    """`Var_P(s_Q − s_P)` from `start`: II.5 at the statistic `lr` (II.28(b)), one linear solve."""
    pair = common.two_pricings(p, q)
    return float(statistic_variance(pair.frame, pair.log_P - pair.log_Q).array[pair.start(start)])


def two_law_powered_sums(p: Any, q: Any, alpha: float) -> NamedArray:
    """`Z^{(α)}(R) = Σ_{τ∈Der(R)} P(τ)^α Q(τ)^{1−α}`, the least solution of II.28(c).

    `inf` where the sum diverges, or exceeds a double; the result's `.log` tells the two apart. In the mask
    case the sum runs over the derivations `P` reaches (`0^α = 0`; at `α = 0` the `Q`-mass of those
    derivations, II.D14), `0` at a rule the mask pruned.

    Lean: `PricedGrammars.TreeSystem.twoLawPoweredSum_eq_treeTotal` (the two-law powered sum is the tree total
    at the coefficient `P(p|R)^α Q(p|R)^{1−α}`, zero where `P` is zero), so it is the least solution
    (`PricedGrammars.TreeSystem.treeStep_treeTotal`,
    `PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate`).
    """
    pair = common.two_pricings(p, q)
    alpha = _order(alpha)
    log_Z = log_least_solution(pair.grammar, _two_law_log(pair, alpha))
    return pair.full.log_rule_map(pair.lift(log_Z, -math.inf))


def renyi_divergence(p: Any, q: Any, alpha: float, start: str | None = None) -> float:
    """`D_α(P ‖ Q) = ln Z^{(α)}(s)/(α − 1)` for `α ≥ 0, α ≠ 1`; `D_1 = KL_s(P ‖ Q)` (II.D14, II.28(c)).

    `inf` where `Z^{(α)}(s)` diverges (above the divergence order). Nonnegative; near `α = 1` the quotient is
    read in the form that keeps its digits (`common.tilted_mean`), so it runs into `KL_s(P ‖ Q)`.
    """
    alpha = _order(alpha)
    if alpha == 1:
        return divergence(p, q, start)
    pair = common.two_pricings(p, q)
    s = pair.start(start)
    log_Z = log_least_solution(pair.grammar, _two_law_log(pair, alpha))
    if math.isinf(log_Z[s]):
        return math.inf
    value = common.tilted_mean(pair.grammar, pair.log_P, pair.log_P - pair.log_Q, alpha - 1, log_Z, s,
                               _frame_rows(pair))
    return max(value, 0.0)  # nonnegative: at two equal laws the rounding can carry it below zero


def divergence_order(p: Any, q: Any, start: str | None = None) -> float:
    """`α_c = sup{α ≥ 1 : Z^{(α)}(s) < ∞}` (II.D14); `inf` when no cyclic component is reachable.

    The largest order at which the Rényi divergence from `start` stays finite. In the mask case the
    components are read through the productions `P` uses (II.33). Where the floats settle no verdict on the
    sum at an order, the two-law radii of the components do: one above one means infinite (II.33(b)), all below
    one mean finite when the reach is linear (II.33(d)). `Undecided` when neither settles any order past the
    last finite one. The verdicts are certified for the rows as the floats hold them, not for the exact pricing outputs.
    """
    pair = common.two_pricings(p, q)
    g = pair.grammar
    s = pair.start(start)
    radii = _radius_verdicts(pair, s)
    if not radii:
        return math.inf
    references = np.asarray(g.C_sparse.sum(axis=1)).ravel()[common.reach(g, s)[g.prod_rule]]
    linear = references.max() <= 1

    def beyond(alpha: float) -> bool:
        try:
            return not np.isfinite(log_least_solution(g, _two_law_log(pair, alpha))[s])
        except Undecided:
            verdicts = [decided(radius, alpha) for radius in radii]
            if any(verdicts):
                return True
            if linear and None not in verdicts:
                return False
            raise

    return _crossing(beyond)


def divergence_order_bound(p: Any, q: Any, start: str | None = None) -> float:
    """`min_C α_C`, `α_C = sup{α ≥ 1 : ρ(M^{(α)}|C) ≤ 1}` over reachable cyclic components (II.33(c)).

    An upper bound on the divergence order `α_c`, equal to it on the linear grammars (II.33(d)). In the mask
    case the components are read through the productions `P` uses (II.33).
    """
    pair = common.two_pricings(p, q)
    return min((_crossing(beyond) for beyond in _radius_verdicts(pair, pair.start(start))), default=math.inf)


def _radius_verdicts(pair: common.TwoPricings, s: int) -> list:
    """Per cyclic component `C` that `s` reaches, the certified verdict `α ↦ ρ(M^{(α)}|C) > 1`."""
    g = pair.grammar
    verdicts = []
    for piece in common.cyclic_pieces(g, common.reach(g, s)):
        refs = piece.inside.tocoo()  # M^{(α)}|C, one entry per production and rule it refers to inside C
        order = np.argsort(piece.rule_of[refs.row], kind="stable")
        prods, rows, cols, counts = piece.prods[refs.row], piece.rule_of[refs.row], refs.col, refs.data
        edges = tuple(x[order] for x in (prods, rows, cols, counts))

        def beyond(alpha: float, edges=edges, size=len(piece.rules)) -> bool:
            prods, rows, cols, counts = edges
            with np.errstate(over="ignore", invalid="ignore"):
                ln_a = _two_law_log(pair, alpha)[prods]
            if not np.all(np.isfinite(ln_a)):
                return True  # a coefficient past a double: beyond
            top, scaled, error = _balanced(rows, cols, ln_a, size)
            M = sp.csr_matrix((counts * np.exp(scaled), (rows, cols)), shape=(size, size))
            # the radius of `M` lies between one and its number of references: a threshold past `e^{±50}` reads the same
            cert = certify_radius(M, float(np.clip(-top, -50.0, 50.0)), entry_error=max(ENTRY_ERROR, error))
            if cert.undecided:
                raise Undecided(f"the floats cannot tell whether the two-law radius at alpha = {alpha!r} is "
                                f"past one: {cert.describe()}", cert, cert.float_estimate)
            return cert.infinite

        verdicts.append(beyond)
    return verdicts


def _balanced(rows: np.ndarray, cols: np.ndarray, logs: np.ndarray, size: int) -> tuple[float, np.ndarray, float]:
    """`(t, scaled, error)` with `scaled = logs − t + d[cols] − d[rows]` at most zero up to rounding: the matrix with
    these logs has `e^{−t}` times the radius of the one with `logs`, whatever `d` is, and its entries are in the range
    of a double however far apart the rows of the first lie. `t` is the largest mean of `logs` along a cycle (Karp's
    recursion on the heaviest walks of each length), `d` the heaviest walks at `logs − t`; `rows` ascending, each rule
    present, the graph strongly connected. `error` bounds the relative rounding of `exp(scaled)`."""
    first = np.searchsorted(rows, np.arange(size))
    walks = np.zeros((size + 1, size))
    for k in range(size):
        walks[k + 1] = np.maximum.reduceat(logs + walks[k][cols], first)
    lengths = np.arange(size)[:, None]
    t = float(np.max(np.min((walks[size] - walks[:size]) / (size - lengths), axis=0)))
    d = np.max(walks[:size] - lengths * t, axis=0)
    error = 8 * U * float(np.max(np.abs(logs)) + abs(t) + 2 * np.max(np.abs(d)) + 1.0)
    return t, logs - t + d[cols] - d[rows], error


def _crossing(beyond: Any) -> float:
    """The order `α ≥ 1` where a monotone CERTIFIED verdict turns true (doubling, then bisection on
    `certify.bisect_convergence`, which never reads an undecided probe as either side), `inf` when it is still
    false at `MAX_ORDER`, and `Undecided` when the floats settle nothing there."""
    lo, hi = 1.0, 2.0
    while (verdict := decided(beyond, hi)) is not True:
        if hi >= MAX_ORDER:
            if verdict is None:
                raise Undecided(f"the floats place the order above {lo:.6g} and settle no upper end up to {MAX_ORDER:g}")
            return math.inf
        lo, hi = (hi if verdict is False else lo), 2 * hi
    return bisect_convergence(beyond, lo, hi, lambda a, b: b - a <= TOLERANCE * b).value


def _frame_rows(pair: common.TwoPricings) -> np.ndarray:
    """`KL_R(P ‖ Q) = Σ_p P(p|R) lr_p` at the frame's rules, `lr_p = ln(P(p|R)/Q(p|R))
    = ln(m_p Γ̄(R) Γ̄′(p) / (m′_p Γ̄′(R) Γ̄(p)))` (II.D14), read on the productions `P` uses."""
    return common.row_divergence(pair.grammar, pair.log_P, pair.log_Q, pair.dropped)


def _reverse_rows(p: Any, q: Any) -> np.ndarray | None:
    """`KL_R(P ‖ Q)` on `p`'s skeleton when `q` is the pricing of a mask of it (else None): `+inf` at a
    rule where `Q` has a zero (a masked production, or no row at a pruned rule), the divergence elsewhere."""
    g = p.grammar
    positions = common.mask_positions(q.grammar, g)
    if positions is None:
        return None
    log_Q = np.full(len(g.productions), -np.inf)
    log_Q[positions] = common.log_output(q)
    zero = np.isinf(log_Q)
    log_P = common.log_output(p)
    rows = common.row_divergence(g, log_P, np.where(zero, log_P, log_Q))
    rows[common.row_sum(g, zero.astype(float)) > 0] = math.inf
    return rows


def _two_law_log(pair: common.TwoPricings, alpha: float) -> np.ndarray:
    """`ln(P(p|R)^α Q(p|R)^{1−α})` per production of the frame (where `P` is positive)."""
    return alpha * pair.log_P + (1 - alpha) * pair.log_Q


def _order(alpha: Any) -> float:
    alpha = common.real(alpha, "the order alpha")
    if not alpha >= 0:
        raise InvalidArgument(f"the order must be a finite alpha >= 0, got {alpha!r}")
    return alpha
