"""Moves that name a law and install its share vector: the escort, the geometric mixture, the size tilt.

A law named by a property is installed ONLY as the share vector the chart reads off it at the
charge in force: probabilities are output only. Nothing here edits a probability row.

**Escort (II.38).** For `β` above the discovery exponent `β*` the law `P_β(τ) = P(τ)^β / Y_β(s)` is
the law of the rows

    Q_β(p|R) = P(p|R)^β Π_S Y_β(S)^{c_p(S)} / Y_β(R),        Y_β(R) = Σ_{τ∈Der(R)} P(τ)^β,

which are proper, strictly positive and subcritical; the installed shares are `m_β = χ_γ⁻¹(Q_β)`.
`β = 1` returns the pricing; `β = 1/2` is the community's square-root sampling, admissible exactly
when `β* < 1/2`; at and below `β*` there is no escort and the move is refused with the exponent.
"Is `β` above `β*`?" (`β*` is the escort's abscissa of convergence) is decided by a certificate at `β`
itself, not by comparing with a float estimate of `β*` (a certificate checked under outward rounding): `β > β*` exactly when `Y_β` is
finite and the dressed matrix — similar to the powered system's Jacobian at `Y_β` — has radius below one
(II.38(b)), and that is certified by a checked supersolution `b ≥ Y_β` with the Jacobian's radius at `b`
checked below one
(`systems.certified_least_solution(strict=True)`; `PricedGrammars.BatchCollision.poweredSum_le_of_poweredStep_le`).
A refusal names `β*`; a `β` within rounding of `β*` is `Undecided`.

**The admission certificate (II.38(e)).** `escort_certificate` gives the margin form of the same
decision: a margin `x > 1` and a vector `b` with `T_{x·P^β}(b) ≤ b` (a supersolution test of the tree operator
at the weights `x·P(p|R)^β`, rounded up, so of a table above them). Such a pair gives `Y_β(s) ≤ b(s)`, the
escort at `β` proper, strictly positive, subcritical and chart-defined, and `β > β*` when `β > 0`;
conversely every `β > β*` has one. `b` is read as `e^{log_b}` (a real number, not a float), and the
check is made in logarithms with every step rounded up; the candidate `b` is the certified least
solution at `x²·P^β` (its upper brackets), which the operator at `x·P^β` maps below itself by the factor
`1/x`, `x²` tried as the named-law install's size verdict tries its factor. (The returned `x` is `e^{ln x}` read in
floats; the check used `ln x` rounded up.)

**Geometric mixture (II.39).** For two pricings on one skeleton and `α ∈ [0, 1]` the law
`μ_α(τ) = P(τ)^α Q(τ)^{1−α} / Z^{(α)}(s)`, `Z^{(α)}(R) = Σ_τ P(τ)^α Q(τ)^{1−α} ≤ 1`, is the law of the rows

    Q_α(p|R) = P(p|R)^α Q(p|R)^{1−α} Π_S Z^{(α)}(S)^{c_p(S)} / Z^{(α)}(R),

subcritical by the weighted-mean inequality; installed as `m_α = χ_γ⁻¹(Q_α)` at the first pricing's
charge. It is NOT the row-by-row geometric mean, and the escort is NOT the row-wise power.

*Outside `[0, 1]` (II.39(e)).* The orders with `Z^{(α)}(s) < ∞` form an interval `I ⊇ [0, 1]`. At every
order in the interior of `I` (for a mask pricing first, every interior order above one) the same rows are
proper, strictly positive on the productions `P` uses, subcritical, and chart-defined; at a finite
endpoint of `I` where the sum is finite the mixture is critical and the chart refuses it; beyond `I` the
normaliser is infinite. `geometric_mix` accepts every finite order and lets the named-law install decide which case an
order is in: the certified least solution says finite or infinite, and the size verdict (a checked
margin `x > 1` with `Z_{xω}` finite, II.38(e)'s certificate, or the chart's sign check) says
subcritical; a finite normaliser at an endpoint of `I` is refused as critical, and an order within
rounding of an endpoint is `Undecided` (a `Refused`). No float estimate of the endpoint is compared with `α`.

**Size tilt (I.37).** For `x > 0` the law `P_x(τ) = P(τ) x^{|τ|} / Z_s(x)` (I.D18) is the law of the rows
`P_x(p|R) = P(p|R) x Π_S Z_S(x)^{c_p(S)} / Z_R(x)`, `Z` the least solution of the tree system at the weights
`x·P(p|R)` (I.D19): a named law of a weight table, installed the same way. Below the radius of
convergence `x_P = sup{x : Z_s(x) < ∞} = e^{−𝒫(1)}` it is proper, strictly positive, subcritical and the pricing of
exactly one share vector at every charge (I.37(a)); at and beyond `x_P` no share vector prices to it
and the move is refused (I.37(c)); the tilt at `x` of the flat law at `x_U` is the flat law at `x_U x`
(I.37(d), I.29(e)). Below `x_P` its expected size is
continuous in `x`, and strictly increasing unless every derivation has one size (I.37(e),
`PricedGrammars.Book.ChapterI.sizeTiltExpectedSize_continuousOn_strictMonoOn`).

**One install (I.35).** The three laws are named laws of a weight table (I.D21) — `P(p|R)^β` and
`P(p|R)^α Q(p|R)^{1−α}`, `x·P(p|R)` — and are installed through `named.install_named_law`: the normaliser as a
certified least solution, the rows, the size verdict, the shares read off the chart. The bridge lemmas
say each is an instance of I.35's installable named law with its size finite (`PricedGrammars.NamedLaw.escortLaw_door`,
`PricedGrammars.NamedLaw.geometricMixture_door`). Their normalisers are tree totals: the escort's
the powered sum (`PricedGrammars.TreeSystem.poweredSum_eq_treeTotal`, its Jacobian at `Y_β`
`PricedGrammars.TreeSystem.censusJacobian_rpow_eq_treeJacobian`), the mixture's the two-law sum
(`PricedGrammars.TreeSystem.twoLawPoweredSum_eq_treeTotal`).

## Implements
I.37(a), (c), (d), (e) (`size_tilt`); G83 (II.38(a)–(c), (e) the margin certificate), G89 (II.39(a)–(e); (e) Lean `PricedGrammars.Book.ChapterII.geometricMixtureRows_safe_of_mem_interior`,
`PricedGrammars.Book.ChapterII.geometricMixtureRows_safe_of_mem_interior_mask`, its witness II.39′ `PricedGrammars.Book.ChapterII.witness_treeSkeleton_criticalEndpoint`); I.35 (the installable named law).

## Scope
Floating point: the least solutions are those of `systems.certified_least_solution`, and a law too close to
its boundary of convergence for the sign check of the chart is refused (`Refused`, with the measured spectral radius). The
mask case of II.39 is offered: a first pricing that is the pricing of an admissible mask of the
second's skeleton (recognised from the two grammars, `measure.common.two_pricings`) at every order
`α > 0` (II.D21's `(0, 1]`, and above one II.39(e)'s mask clause; `α ≤ 0` is refused);
the mixture is solved and installed on the mask's restriction, the preconditioned support of `P`
(II.39(c)), at the first pricing's charge. A mask pricing second is refused (II.D14: `Q` strictly
positive). A cut pricing as the first is installed through the chart of its cut skeleton (I.22).
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from .. import named
from ..certify import down, up
from ..certify import gamma as rounding_gamma
from ..errors import GrammarError, InvalidArgument, Refused, SolveFailed, Undecided
from ..measure.common import log_output, two_pricings
from ..measure.counting_sequence import discovery_exponent, pressure
from ..priced import PricedGrammar, install_named_law, price
from ..systems import certified_least_solution
from .frame import read_pricing
from .inputs import real_number


def escort(priced: PricedGrammar, beta: float) -> PricedGrammar:
    """The escort of order `β`: the law raised to `β`, renormalised, installed as its chart shares (G83).

    Refused unless `β` exceeds the discovery exponent `β*` of the pricing; the message names `β*`.
    """
    priced = read_pricing(priced)
    beta = real_number(beta, "beta")
    g = priced.grammar
    log_P = log_output(priced)
    if not beta > 0:
        raise Refused(_abscissa_reason(beta, discovery_exponent(priced)))
    try:  # β > β* exactly when Y_β is finite with the dressed radius below one (II.38(b)): certified
        solution = certified_least_solution(g, beta * log_P, strict=True)
    except Undecided as err:
        raise Undecided(f"no escort at beta = {beta:g}: the floats cannot tell whether beta is above the "
                        f"abscissa of convergence beta* = {discovery_exponent(priced):.10g} ({err})", err.certificate,
                        err.spectral_radius) from err
    if not np.all(np.isfinite(solution.log)):
        raise Refused(_abscissa_reason(beta, discovery_exponent(priced)))
    # the named law of the weights P(p|R)^β: normaliser Y_β, rows the escort rows, size finite above the
    # abscissa beta* (PricedGrammars.NamedLaw.escortLaw_door); the install re-checks the size (defensive)
    return _install(priced, beta * log_P, f"the escort at beta = {beta:g}", solution)


def size_tilt(priced: PricedGrammar, x: float) -> PricedGrammar:
    """The size tilt at `x` (I.D18, I.37): `P_x(τ) ∝ P(τ) x^{|τ|}`, installed as its chart shares.

    The named law of the weights `x·P(p|R)` through the chart as a named law (I.35): below the radius of
    convergence `x_P` the pricing of exactly one share vector at the charge in force (I.37(a)); at and
    beyond it refused, the message naming `x_P = e^{−𝒫(1)}` (I.37(c)); `x = 1` returns the pricing's own law. At the flat
    base the tilt at `x` is the flat law at `x_U x` (I.37(d)). Lean: `PricedGrammars.Book.ChapterI.sizeTiltRows_safe_of_lt_sizeWall`, `PricedGrammars.Book.ChapterI.sizeTilt_refusal_at_sizeWall`,
    `PricedGrammars.Book.ChapterI.sizeTiltRows_flatLaw_tilt_eq`. Its expected size is finite and continuous on `(0, x_P)`,
    strictly increasing unless every derivation has one size (where it is constant), tends to the least size as
    `x → 0` and, where `x_P` is finite, to infinity as `x → x_P` (I.37(e),
    `PricedGrammars.Book.ChapterI.sizeTiltExpectedSize_continuousOn_strictMonoOn`).
    """
    priced = read_pricing(priced)
    x = real_number(x, "the size tilt's x")
    if not x > 0:
        raise InvalidArgument(f"the size tilt is stated at x > 0 (I.D18), got {x!r}")
    what = f"the size tilt at x = {x:g}"
    try:
        return _install(priced, np.log(x) + log_output(priced), what)
    except Refused as err:
        radius = math.exp(-pressure(priced, 1.0))
        if isinstance(err, Undecided):
            raise Undecided(f"{err.reason}; x may be at the radius of convergence x_P = {radius:.12g} (I.37(c))",
                            err.certificate, err.spectral_radius) from err
        raise Refused(f"{err.reason}: x = {x:g} is at or beyond the radius of convergence x_P = {radius:.12g}, where no "
                      f"share vector prices to the tilt (I.37(c))", err.spectral_radius) from err


def geometric_mix(p: PricedGrammar, q: PricedGrammar, alpha: float) -> PricedGrammar:
    """The normalised geometric mean `P^α Q^{1−α}` of two derivation laws, installed as chart shares (G89).

    `p` and `q` are on one skeleton (any charges, any shares); the result is at `p`'s skeleton and
    charge. `α` is the weight of the first law, as `t` is in `mix(p, q, t)`: `α = 1` returns `p`'s law at that
    charge, `α = 0` returns `q`'s. Every finite order is
    accepted: inside `[0, 1]` the mixture always installs (II.39(a)–(c)); outside it installs exactly
    when the order is interior to the finiteness interval `I` (II.39(e)), and is refused as critical at a
    finite endpoint of `I`, or with an infinite normaliser beyond it.

    `p` may be the pricing of an admissible mask of `q`'s skeleton (II.39, II.D21; `α > 0`): the
    mixture then vanishes off the productions `p` uses, is strictly positive on them, and is installed
    on `p`'s restriction (the preconditioned support of `P`) at `p`'s charge.
    """
    p, q = read_pricing(p), read_pricing(q)
    alpha = real_number(alpha, "alpha")
    pair = two_pricings(p, q)
    if pair.masked and not alpha > 0.0:
        raise InvalidArgument("the geometric mixture with a mask pricing first is stated at alpha > 0 "
                              "(II.D21, II.39(e)): at alpha <= 0 the weights P^alpha do not vanish off the "
                              "productions it uses")
    # the named law of the weights P^α Q^{1−α}: normaliser Z^{(α)} ≤ 1, rows the mixture's rows, and its size
    # finite by the weighted-mean inequality — a theorem, not a check: two pricings are proper and
    # subcritical, Q strictly positive (PricedGrammars.NamedLaw.geometricMixture_door,
    # PricedGrammars.NamedLaw.sizeTotal_geometricMixtureWeights_ne_top,
    # PricedGrammars.Skeleton.geometricMixtureLaw_size_bound; the mask case on the
    # preconditioned support of P, PricedGrammars.NamedLaw.geometricMixture_mask_door). The install's
    # own size check and the chart's sign check are defensive here.
    # Outside [0, 1] the size is not a theorem at every order: II.39(e) gives it at the interior of the
    # finiteness interval I (II.39(e), PricedGrammars.Book.ChapterII.geometricMixtureRows_safe_of_mem_interior, PricedGrammars.Book.ChapterII.geometricMixtureRows_safe_of_mem_interior_mask), and the install's certified verdicts decide it.
    log_a = alpha * pair.log_P + (1.0 - alpha) * pair.log_Q
    what = f"the geometric mixture at alpha = {alpha:g}"
    if 0.0 <= alpha <= 1.0:
        return _install(pair.frame, log_a, what)
    try:
        return _install(pair.frame, log_a, what)
    except Refused as err:
        side = ("beyond the finiteness interval I of the two-law sum, or at its endpoint, where the mixture "
                "is critical and the chart refuses it (II.39(e))")
        if isinstance(err, Undecided):
            raise Undecided(f"{err.reason}; alpha may be at the endpoint of I (II.39(e))", err.certificate,
                            err.spectral_radius) from err
        raise Refused(f"{err.reason}: alpha = {alpha:g} is {side}", err.spectral_radius) from err


@dataclass(frozen=True, eq=False)
class EscortCertificate:
    """II.38(e)'s admission certificate at `β`: a margin `x > 1` and `b = e^{log_b} ≥ 0` per rule with
    `T_{x·P^β}(b) ≤ b`, checked in logarithms with every step rounded up (`check_slack` is the least
    `log_b(R) − (upper bound of ln T(b)(R))`, at least zero). Then `Y_β ≤ b` and the escort at `β` is admitted."""

    beta: float
    x: float
    log_b: np.ndarray
    check_slack: float


def escort_certificate(priced: PricedGrammar, beta: float) -> EscortCertificate:
    """The margin certificate of II.38(e) at `β ≥ 0`, or `Refused` (naming `β*`) when none is found.

    Lean: II.38(e), `PricedGrammars.Book.ChapterII.escort_certificate`, `PricedGrammars.Book.ChapterII.exists_escort_certificate` (`PricedGrammars.Skeleton.escort_certificate`,
    `PricedGrammars.Skeleton.exists_escort_certificate`); the post-fixed point bound `PricedGrammars.TreeSystem.treeTotal_le_ofReal_of_postfixed`.
    """
    priced = read_pricing(priced)
    beta = real_number(beta, "beta")
    if not beta >= 0.0:
        raise InvalidArgument(f"beta must be at least 0 (II.38(e)), got {beta}")
    g = priced.grammar
    log_w = up(beta * log_output(priced))  # a table above P^β: the upward rounding of the powers suffices
    try:
        at_one = certified_least_solution(g, log_w)
    except Undecided as err:
        raise Undecided(f"no admission certificate at beta = {beta:g}: the floats cannot place the powered "
                        f"system ({err})", err.certificate, err.spectral_radius) from err
    if np.any(np.isposinf(at_one.log)) or np.any(np.isnan(at_one.radius)):
        raise Refused(_abscissa_reason(beta, discovery_exponent(priced)) if beta > 0 else
                      f"no admission certificate at beta = 0: the derivations are infinitely many "
                      f"(beta* = {discovery_exponent(priced):.10g})")
    r = float(np.max(at_one.radius, initial=0.0))
    step = min(1.0, (1.0 - r) ** 2 / 4)
    for k in range(named.SIZE_TRIES + 3):
        x = 1.0 + step / named.SIZE_SHRINK ** k
        if x == 1.0:
            break
        log_x = float(np.log(x))
        try:  # b from the solution at x; the check at the margin √x, which leaves T_{√x·P^β}(b) ≈ b/√x
            sol = certified_least_solution(g, up(log_w + log_x))
        except (Undecided, SolveFailed):
            continue
        if not np.all(np.isfinite(sol.upper)):
            continue
        log_margin = float(up(log_x / 2))
        slack = _supersolution_slack(g, up(log_w + log_margin), sol.upper)
        if slack >= 0.0 and log_margin > 0.0:
            return EscortCertificate(beta, float(np.exp(log_margin)), sol.upper.copy(), slack)
    raise Refused(f"no admission certificate at beta = {beta:g} found by the floats (a margin x > 1 with a checked "
                  f"post-fixed point): beta is at or within rounding of the abscissa of convergence beta* = "
                  f"{discovery_exponent(priced):.10g}")


def _supersolution_slack(g, log_w: np.ndarray, log_b: np.ndarray) -> float:
    """`min_R (log_b(R) − U(R))` with `U(R) ≥ ln Σ_{p∈R} e^{log_w(p)} Π_S b(S)^{c_p(S)}` (`b = e^{log_b}`),
    every step rounded up: the dot products padded by their rounding, the exponentials and the sum by a
    relative `γ`."""
    C = g.C_sparse
    k = np.diff(C.indptr).astype(float)
    t = log_w + C @ log_b
    t = up(t + rounding_gamma(k + 2) * (np.abs(log_w) + abs(C) @ np.abs(log_b)))
    r = g.prod_rule
    top = np.full(len(g.rules), -np.inf)
    np.maximum.at(top, r, t)
    terms = up(np.exp(up(t - top[r])) * up(1.0 + 4 * 2.0**-53))
    total = up(np.bincount(r, terms, minlength=len(g.rules)) * up(1.0 + rounding_gamma(g.n.astype(float) + 2)))
    log_total = np.log(total)
    log_total = up(log_total + 4 * 2.0**-53 * np.maximum(1.0, np.abs(log_total)))  # the logarithm's own error
    upper = up(log_total + top)
    return float(np.min(down(log_b - upper)))


def _abscissa_reason(beta: float, abscissa: float) -> str:
    if abscissa > 0:
        return (f"no escort at beta = {beta:g}: it must exceed the discovery exponent "
                f"beta* = {abscissa:.10g} (the abscissa of convergence; the escort law has infinite mass at and "
                f"below it)")
    return (f"no escort at beta = {beta:g}: beta must be positive here (beta* = 0: finitely many "
            "derivations, or a polynomial counting sequence), the escort being stated for beta > beta* (II.38). "
            "At beta = 0 the sum Y_0 is the number of derivations and gives the uniform law over them, "
            "a different object that is not offered; a negative beta is outside II.38")


def _install(priced: PricedGrammar, log_weights: np.ndarray, what: str, solution=None) -> PricedGrammar:
    """Install the law named by the weights `ln ω = log_weights` on `priced`'s skeleton at the charge in
    force: the share vector the chart reads off it (`priced.install_named_law`, I.35), in logs, so a
    row probability below the smallest double keeps its share; only its float view is zero. `solution`:
    the certified least solution of the same tree system, when the caller has it (the escort's
    certificate above `β*`). The install's refusals ("normaliser infinite", "infinite expected size") keep their reasons."""
    installed = install_named_law(priced.grammar, log_weights, priced.resolved_charge, what, solution)
    try:
        return price(priced.grammar, priced.resolved_charge, log_shares=installed.log_shares,
                     warm_start=priced.solved_charge.array)
    except (Refused, GrammarError, SolveFailed) as err:
        raise Refused(f"{what} is critical or too close to critical for double precision: {err}") from err
