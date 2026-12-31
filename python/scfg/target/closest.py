"""Count conditions: the pricing closest to a base among all laws meeting them, or a certificate (G88).

Given a base law `P_b` (a priced grammar's output) and finitely many linear conditions on the expected
production uses `U(p)` from the start (`expect.py`), the program answers in one of three ways.

**The closest law.** If some share vector meets the conditions, exactly one law is closest to the base
in derivation divergence among ALL laws on derivations meeting them (VI.31(b), (c)). It is named by a
formula (VI.31(e), I.D16): with one multiplier `ζ_i` per condition, weigh each production by
`P_b(p|R)·e^{−Σ_i ζ_i a_i(p)}` and take the named law

    e^{π(R)} = Σ_{p∈R} P_b(p|R) e^{−Σ_i ζ_i a_i(p)} Π_S e^{c_p(S) π(S)}       (least solution),
    P⋆(p|R)  = P_b(p|R) e^{−Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)}.

`ζ_i ≥ 0` on a `<=` condition, `≤ 0` on a `>=` condition, free on an equality. The law `P⋆` is read
back off by the chart as a share vector at the charge in force and installed as that; no
row is edited.

**How it is found: Newton's method on the count function.** By VI.31(b) the expected uses of `P⋆`
are the one minimiser of the count function

    𝒟(U) = Σ_R Σ_{p∈R} U(p) ln(U(p) / (U(R)·P_b(p|R)))

over the positive vectors that conserve flow with root mass one at the start and meet the conditions
(when that set is empty, or holds only vectors with a zero use, Newton's method finds no strictly
positive answer, and the peel decides). That problem has
no boundary of divergence: `𝒟` is finite and smooth at every positive `U`, convex, and falls with infinite slope toward
every face, so the minimiser is interior. Its optimality conditions are exactly the exponential form,
with `ζ` the multipliers of the conditions and `π` those of the flow equations:

    ln(U(p)/(U(R)·P_b(p|R))) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R).

It is solved by Newton's method (`newton.py`) in five moves (`uses.py`):
- *Start at the base.* From the base's own expected uses (`𝒟 = 0` there), the conditions reached as
  residuals: while the equations do not hold, each step goes as far toward them as positivity allows.
- *An active set first.* The inequalities the base violates are held as equalities with the
  equalities and the rest dropped; an inequality the answer violates is then held, a held one whose
  multiplier has the wrong sign dropped, until neither is left: then every inequality is met, its
  multiplier signed, and zero where it is not held. No slack and no barrier: on a heavy-tailed law a
  condition's multiplier is tiny per unit of the condition (`3·10⁻¹⁰` for a 10% move of the expected
  size at 1,000 synthetic rules), and a barrier's pull in nats against it drives the path toward a
  face. When this does not settle (Newton's method fails on some held set, or a set recurs), the
  moves below decide, each inequality given a slack.
- *A barrier on the slacks.* `𝒟 − μ Σ ln s`, `μ` lowered tenfold from a pull of `BARRIER_START` nats
  on the smallest slack, so a condition with little room is not pushed open at the expense of `𝒟`.
- *Crossover.* At `μ = BARRIER_CROSS` the inequalities whose slacks are at the barrier's scale are
  held as equalities and the others dropped, and Newton's method finishes without slacks — kept when
  the dropped ones still hold and the held ones' multipliers have their signs (else the barrier goes
  on down to `BARRIER_END`). A slack of `μ/ζ` with `μ → 0` makes the barrier's last systems ill
  conditioned; the crossover's are not.
- *Tight inequalities.* An inequality that every vector meeting the conditions meets with equality
  leaves its slack no room; when the barrier fails, linear programs (sparse, HiGHS) find those, they
  are held as equalities, and the barrier starts again; last, it starts from the linear programs' own
  interior point instead of the base.
Each Newton step is solved in one of two ways (`newton.py`). With few conditions, through the grammar:
the flow-constrained block reduces to two solves of the program's linear engine, component by
component over the condensation, and the conditions to their `k × k` Schur complement — no
factorisation of anything the size of the grammar. Where that loses the digits it needs (a
heavy-tailed law: a size variance of `4·10¹⁹` at 4,000 synthetic rules, expected sizes of `10¹⁸`
from rules visited `10⁻²²` times), the whole Newton system is factored instead, sparse, in the
entropy's own metric (`√U`), the per-rule Hessian carried by one extra unknown per rule.

The law is read two ways and the first whose pricing meets the conditions, those of nonzero multiplier with
equality (`_report`), is installed: the formula at the multipliers (its expected uses conserve flow
by construction, which keeps a nearly closed cyclic component exact), then the rows of the expected uses,
`U⋆(p)/U⋆(R)`.

Why not the dual over the multipliers (`max_ζ −ln Z_ζ(s) − ζ·ā`, `k` unknowns)? Its curvature is the
covariance of the conditions' statistics, which on a grammar of long chains of components is
astronomically larger than their means (a base of expected size 614 with size variance `4·10¹⁹` at
4,000 rules), and the boundary where the tilted law turns critical sits within `10⁻⁹` of `ζ = 0`: Newton
steps there are not modelled by a quadratic, and the multipliers needed to meet the conditions are
below the floats' resolution of `ζ`. The count function sees only the expected uses, which are modest.

**A refusal certificate.** If no share vector meets them, a certificate of one number per condition (`ζ_i`, signed as
above) and one per rule (`π(R)`) proves it (VI.D17, VI.31(d)): the reduced cost `r(p) = Σ_i ζ_i a_i(p) + π(R) − Σ_S
c_p(S) π(S)` is `≥ 0` at every production, and the total `Σ_i ζ_i ā_i + π(s)` is `< 0` — or `≤ 0` with `r(p) > 0`
somewhere. (Summing `r(p)·U(p)` over any flow-conserving `U ≥ 0` gives `Σ_i ζ_i a_i·U + π(s) ≤` the total, so `U`
cannot meet them, or must put zero uses wherever `r > 0`.) It is found by linear programming and proved in exact
arithmetic before it is returned (`certificate.py`), as VI.31(d) and VI.31(j)
(`PricedGrammars.Book.ChapterVI.countConditions_refusal_theory`,
`PricedGrammars.Book.ChapterVI.not_usesMeetCountConditions_iff_peel_refusal`) ask of a refusal. The linear programs
run only when Newton's method finds no answer, or one whose uses all but vanish at some production (`FACE`): a
strictly positive answer meeting the conditions is otherwise itself the sign that some share vector meets them. Where
neither an answer nor a certificate is found, `SolveFailed` says so and claims nothing about the conditions.

**The face: peel, then answer or refuse with the chain** (VI.31(j), VI.32). When the flow equations admit a
nonnegative solution meeting the conditions but none that is strictly positive, no share vector meets them, and the
flow equations alone do not decide the request: they can balance on a cyclic component no derivation enters
(VI.32(b)). The forced zeros are then peeled round by round (`certificate.peel`): each round is a certificate of total
`≤ 0` on the skeleton left, its productions of positive reduced cost masked and the orphans pruned. Either a round of
negative total ends the chain — the refusal carries every round (`RefusedConditions.chain`), each proved in exact
arithmetic as above, together a proof that no law on `Der(s)` meets the conditions — or a strictly positive flow
vector meets them on the peeled skeleton, which is then admissible, and the closest law is found there as above: `𝒟`
with the base's own rows at the kept productions (a law on the face is a law on `Der(s)`, read against `P_b`), the
answer a closed share vector of the base's skeleton priced by its mask (`ClosestLaw.shares`, `.masked`, `.pruned`),
the unique law on `Der(s)`, context-free or not, closest to the base among all laws meeting the conditions
(`PricedGrammars.Skeleton.not_exists_usesMeetCountConditions_iff`, `PricedGrammars.Skeleton.exists_peel_chain`,
`PricedGrammars.Skeleton.isAdmissibleGrammar_precondition_peelMask`,
`PricedGrammars.Skeleton.exists_closest_of_peelMask`; VI.31(j),
PricedGrammars.Book.ChapterVI.not_usesMeetCountConditions_iff_peel_refusal,
PricedGrammars.Book.ChapterVI.countConditions_closest_of_peelMask). At a cut pricing the peeled skeleton keeps the
frozen charge on its support (IV.20(d), as `cut.price_face`). In floats a vector on the face can pass for a strictly
positive one, its forced zeros some `10⁻¹³` of their rules' uses, so the peel runs too when an answer's use falls
below `FACE` of its rule's and of the base's: where a round forces it to zero, the answer is read on the face.

**Checking an answer: the duality gap** (VI.31(h)). Any multipliers `ζ`, signed as above, give a
lower bound on the divergence of EVERY law meeting the conditions, by one solve of the tree system:
weigh each production by `P_b(p|R)·e^{−Σ_i ζ_i a_i(p)}` and read its tree total `Z_ζ(s)` from the
start (the least solution; finite or not, certified either way, `systems.certified_least_solution`).
The dual value `dual(ζ) = −ln Z_ζ(s) − Σ_i ζ_i ā_i` is at most `KL_s(μ ‖ P_b)` for every such law `μ`.
So any share vector `m̂` is checked by its gap `g = 𝒟(t^{m̂}_s) − dual(ζ)`: no law meeting the conditions is
closer to the base than `m̂` by more than `g`, and if `t^{m̂}_s` meets them, `KL_s(P_m̂ ‖ P⋆) ≤ g`. The
certified supersolution `b ≥ Z_ζ` of that solve gives `g_b = 𝒟(t^{m̂}_s) + ln b(s) + Σ_i ζ_i ā_i ≥ g`,
which may stand for `g` (I.33(d)). When `P_m̂` is the named law of those weights (the formula at
`ζ`), `g` is the slackness `Σ_i ζ_i (ā_i − a_i·t^{m̂}_s)`, zero at the closest law; the report carries
both. The check reads multipliers and the base's rows; the tilted law is named, never installed.
(Here `ā_i` and `ζ_i` are the code's signed ones: a `>=` condition is `−a·U ≤ −ā` with multiplier
`−ζ ≥ 0`, an equality the two, so every product `ζ_i a_i`, `ζ_i ā_i` reads unchanged.)

**The cut arm** (VI.31 at a component-supplied charge, IV.20(d)): the conditions read the
expected uses of the cut law on `G` — the base law may itself be the cut law of a cut pricing (VI.D17)
— and the answer, which does not depend on the charge (VI.31(a)), is read back through the chart of
`G_cut` at the frozen charge (VI.24(f), I.22). At a cut pricing `Expect.total_charge()` weighs each
production's uses by its frozen charge: the expected charge over the WHOLE derivation on
`G` (the re-chart's `Γ̄′(s)` at `γ′ = γ_cut`, II.27(b)), not the cut pricing's own solved charge `Γ̄^cut(s)`.

## Implements
G88 (count conditions): VI.D17, VI.31(a) (`KL = 𝒟(U)`, reported), (b) the unique
minimiser read back as shares at any charge, (d) the certificate, (e) the exponential form (the
stationarity is re-read at the solution and reported), (h) the duality gap (`duality_gap`,
`ClosestLaw.duality_gap`), (j) the peel and the closest closed share vector on the peeled skeleton,
or the chain of certificates; VI.32 (the trap: answered on the face, or refused by the chain).

## Scope
Floating point for the answer, no interval certification: the exponential form to `NEWTON_TOLERANCE` nats per
production (`STALL_TOLERANCE` once no descent is left in floating point), the conditions re-read on the installed
pricing to a relative `MATCH`; a refusal is exact (`certificate.py`). The base and the answer are on the base's
grammar (from its start). The Newton system is sparse, of `productions + slacks + 2·rules + conditions` unknowns,
factored by sparse LU. VI.31(g): no bound on the work is claimed; when Newton's method stalls (a condition that leaves
a production's uses within the floats' reach of zero, e.g. `U(S→A) ≤ 10⁻⁷` on VI.32(b)'s grammar) the refusal is
`SolveFailed`, stating the barrier reached and the residuals. The duality gap is offered for a share vector on the
base's skeleton only (VI.31(h)); a peeled answer refuses it. The duality gap: `ln Z_ζ(s)` is certified from above (the
tilted weights rounded up, the supersolution checked under outward rounding), `𝒟(t^{m̂}_s)` from above through the
checked bracket of the answer's solve (`measure.divergence_bracket`), and `d_b`, `g_b` are rounded outward from them,
all against the base's rows as stored; `𝒟(t^{m̂}_s)`, the slackness, `dual(ζ)` and `g` themselves are floating point.
A `Z_ζ(s)` certified infinite gives `d = −∞`, `g = +∞` (the bound says nothing); one the floats cannot decide is
`Undecided`. Multipliers of the wrong sign by less than `SIGN_SLACK` (relative) are read as zero (any multipliers of
the right signs give a valid bound); beyond it they are refused. The answer and the base are on one skeleton. """

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..certify import down, up
from ..certify import gamma as dot_error
from ..charge import Resolved, resolve
from ..errors import InvalidArgument, Refused, SolveFailed, Undecided
from ..grammar import Grammar, NamedArray, ProductionMap
from ..measure import common
from ..measure.divergence import divergence_bracket
from ..priced import log_read_off, price
from ..systems import MATCH, certified_least_solution, log_least_solution
from .certificate import Certificate, Peel, peel
from .expect import Condition, as_conditions
from .problem import TINY
from .uses import closest_uses
from .uses import uses as _uses

FACE = 1e-8  # a use this small against its rule's and the base's is asked for a forced zero
SIGN_SLACK = 1e-9  # a multiplier this far (relative) on the wrong side of zero is read as zero (duality gap)


# -- the answers ------------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class ClosestLaw:
    """The pricing closest to the base among all laws meeting the conditions (VI.31).

    - `priced`: the grammar priced at the charge in force at the shares the chart reads off `P⋆` — on
      the peeled skeleton when the peel forced productions to zero (`chain` not empty; VI.31(j)).
    - `multipliers`: `ζ_i`, one per condition (`≥ 0` on `<=`, `≤ 0` on `>=`, `0` where met strictly;
      on a peeled skeleton, `0` at a condition that reads nothing there).
    - `potentials`: `π(R) = ln Σ_{τ∈Der(R)} P_b(τ) e^{−Σ_i ζ_i X^{a_i}(τ)}`, on the rules of `priced`.
    - `uses`: `U⋆(p)`, the expected uses from the start, on the base's skeleton (zero at the forced
      zeros and the orphans); `values`: `a_i·U⋆` per condition.
    - `divergence`: `KL_s(P⋆ ‖ P_b) = 𝒟(U⋆)` (VI.31(a)).
    - `slackness`: `Σ_i ζ_i (ā_i − a_i·U⋆)`, in nats: zero at the closest law (VI.31(e): a condition met strictly
      has multiplier zero), and here what the floats left, relatively at most `MATCH`.
    - `stationarity_residual`: `max_p |ln(P⋆/P_b) + Σ_i ζ_i a_i(p) − Σ_S c_p(S) π(S) + π(R)|`, read
      from the installed pricing's output at the productions it keeps: the exponential form re-read
      at the solution.
    - `base`: the base law the answer is closest to; `duality_gap()` checks the answer against it.
    - `shares`: the share vector on the base's skeleton: `priced.shares` when nothing was peeled;
      else the closed share vector of VI.31(j) — zero at the forced zeros of the rules the peeled
      skeleton reaches, the support's shares rescaled to rows summing to `n_R`, equal shares at the
      orphans (the book's "any positive shares"; equal shares are an implementation choice).
    - `masked`: the productions of the base's skeleton with share zero in `shares`; `pruned`: the
      orphans; `kept`: the position in the base's skeleton of each production of `priced`.
    - `chain`: the rounds of the peel (`Certificate`s; empty when a share vector meets the conditions),
      each certifying its `forced_zero`.
    """

    priced: Any
    conditions: tuple[Condition, ...]
    multipliers: tuple[float, ...]
    potentials: NamedArray
    uses: ProductionMap
    values: tuple[float, ...]
    divergence: float
    stationarity_residual: float
    base: Any = field(default=None, repr=False)
    shares: Any = field(default=None, repr=False)
    masked: tuple[tuple[str, int], ...] = ()
    pruned: tuple[str, ...] = ()
    kept: Any = field(default=None, repr=False)
    chain: tuple[Certificate, ...] = ()
    slackness: float = 0.0

    def duality_gap(self) -> "DualityGap":
        """The answer checked at its own multipliers (VI.31(h)): `duality_gap(self.priced, self.base,
        self.conditions, self.multipliers)`, the conditions read at the answer's charge. At the closest
        law the gap is zero up to rounding (VI.31(h)(iv)) and agrees with the slackness ((iii)).
        Refused for a peeled answer: VI.31(h) checks a share vector on the base's skeleton, and a
        closed share vector is not one."""
        if self.base is None:
            raise InvalidArgument("this ClosestLaw carries no base to check it against; "
                                  "call duality_gap(answer, base, conditions, multipliers)")
        if self.chain:
            raise InvalidArgument("this answer is a closed share vector on a peeled skeleton (VI.31(j)); "
                                  "the duality gap of VI.31(h) is stated for share vectors on the base's skeleton")
        return duality_gap(self.priced, self.base, self.conditions, self.multipliers,
                           charge=self.priced.resolved_charge)

    def __str__(self) -> str:
        lines = [f"closest law: divergence from the base {self.divergence:.6g} nats; "
                 f"stationarity residual {self.stationarity_residual:.2g}, slackness {self.slackness:.2g}"]
        if self.chain:
            lines.append(f"  on the peeled skeleton ({len(self.chain)} round(s)): masked {list(self.masked)}, "
                         f"orphans pruned {list(self.pruned)}")
        for c, v, z in zip(self.conditions, self.values, self.multipliers):
            lines.append(f"  {c!r:40}  value {v:.6g}  multiplier {z:+.6g}")
        return "\n".join(lines)


# -- the operation ------------------------------------------------------------------------------------


def count_conditions(base: Any, conditions: Any, charge: Any = None) -> ClosestLaw:
    """The pricing closest to `base` among all laws meeting `conditions`, or `RefusedConditions` (G88).

    `base` is a priced grammar (a bare `Grammar` means its unit base, the package's default); `conditions` is a
    `Condition` or a list of them (see `Expect`). `charge` is the charge the answer is read at (default: the base's
    own); the law itself does not depend on it (VI.31(a)). "Closest" is the least `KL(answer ‖ base)`. Conditions the
    base already meets return the base itself, every multiplier 0 (up to rounding). Conditions only a closed share
    vector meets are answered on the peeled skeleton (VI.31(j); `ClosestLaw.chain`). A condition counts as met when it
    is missed by at most `MATCH` (1e-7) of its size, `|ā| + Σ_p |a(p)| U(p)`: conditions that contradict each other by
    no more than that are answered, not refused, and their multipliers mean nothing then (`size == 3` with `size ==
    3.000001`). `SolveFailed` means that the floats found neither an answer nor a refusal: nothing is claimed of the
    conditions then. `p.with_expected_size(n)` is the one-condition recipe. """
    if isinstance(base, Grammar):
        base = base.unit_base()
    conditions = _as_list(conditions)
    g = base.grammar
    resolved = base.resolved_charge if charge is None else resolve(charge, g)
    A, b = _matrix(conditions, g, resolved.values)
    senses = tuple(c.sense for c in conditions)

    log_base = common.log_output(base)
    try:  # a strictly positive answer meets them, to `MATCH`: no certificate needed
        U, zeta, pi = closest_uses(g, log_base, A, b, senses)
    except SolveFailed as failure:  # none found: peel the forced zeros, or refuse with the chain
        peeled = peel(g, conditions, A, b, senses)
        if not peeled.chain:
            raise SolveFailed(f"neither a law meeting the count conditions nor a certificate refusing them was found, "
                              f"and nothing is claimed of them ({failure.reason}); state conditions with more room, or "
                              "an expected size further from the largest the floats resolve") from failure
        return _on_face(base, resolved, peeled, conditions, A, b, senses, log_base)
    log_share_of_base = np.log(U / common.row_sum(g, U)[g.prod_rule]) - np.minimum(log_base, 0.0)
    if np.any(log_share_of_base < math.log(FACE)):  # uses this small may be forced zeros that rounding let through
        peeled = peel(g, conditions, A, b, senses)
        if peeled.chain:
            return _on_face(base, resolved, peeled, conditions, A, b, senses, log_base)
    return _install(base, g, resolved, conditions, A, b, log_base, U, zeta, pi, Peel(g, np.arange(len(U)), ()))


def _on_face(base: Any, resolved: Any, peeled: Peel, conditions: tuple, A: sp.csr_matrix, b: np.ndarray,
             senses: tuple, log_base: np.ndarray) -> ClosestLaw:
    """VI.31(j)(2): the closest law on the peeled skeleton. A strictly positive flow vector meets the conditions
    there, so the skeleton is admissible and VI.31(b), (c) answer on it
    (`PricedGrammars.Skeleton.isAdmissibleGrammar_precondition_peelMask`,
    `PricedGrammars.Skeleton.exists_closest_of_peelMask`;
    PricedGrammars.Book.ChapterVI.countConditions_closest_of_peelMask): `𝒟` reads the base's own rows at the kept
    productions (a law on the face is a law on `Der(s)`, its divergence from `P_b`), and the answer is a closed share
    vector of the base's skeleton priced by its mask. A condition that reads no kept production is `0 (≤ | ≥ | =)
    ā_i`, met (the peel would have ended in a refusal otherwise), and is left out of the solve, its multiplier
    zero."""
    G, kept = peeled.grammar, peeled.kept
    A_k, log_base_k = A[:, kept].tocsr(), log_base[kept]
    live = np.flatnonzero(A_k.getnnz(axis=1) > 0)
    for i in np.setdiff1d(np.arange(len(b)), live):
        miss = {"<=": -b[i], ">=": b[i], "==": abs(b[i])}[senses[i]]
        if miss > MATCH * max(abs(b[i]), 1.0):
            raise SolveFailed(f"the condition {conditions[i]!r} reads nothing on the peeled skeleton and "
                              "is not met there, yet the peel found no refusal in floating point")
    U_k, zeta_live, pi = closest_uses(G, log_base_k, A_k[live], b[live], tuple(senses[i] for i in live))
    zeta = np.zeros(len(b))
    zeta[live] = zeta_live
    return _install(base, G, _face_charge(resolved, G, kept), conditions, A_k, b, log_base_k, U_k, zeta, pi,
                    peeled)


def _install(base: Any, G: Any, resolved: Any, conditions: tuple, A: sp.csr_matrix, b: np.ndarray,
             log_base: np.ndarray, U: np.ndarray, zeta: np.ndarray, pi: np.ndarray, peeled: Peel) -> ClosestLaw:
    """Read the closest law's rows (`_readings`) back as shares on `G` at `resolved` and install the
    first whose pricing meets the conditions and their slackness (`_report`)."""
    misses = []
    for Q, potentials in _readings(G, log_base, A, U, zeta, pi):
        try:
            with np.errstate(divide="ignore"):
                log_m = log_read_off(G, np.log(Q), resolved)  # on G_cut at a cut pricing (VI.24(f))
            if not np.all(np.isfinite(log_m)):
                misses.append("a share read off the chart is not a positive number")
                continue
            priced = price(G, resolved, log_shares=log_m)
            return _report(base, priced, conditions, A, b, zeta, potentials, log_base, peeled)
        except (SolveFailed, Refused) as err:  # `Refused`: the chart cannot place the law below criticality
            misses.append(err.reason)
    raise SolveFailed("the expected uses closest to the base were found, but no pricing of them could be verified in "
                      f"double precision ({'; '.join(misses)}); conditions further from criticality, a smaller "
                      "expected size say, can be answered")


def _face_charge(resolved: Any, G: Any, kept: np.ndarray) -> Any:
    """The charge of the peeled skeleton: at a cut pricing the frozen charge kept on the support, no new base solved
    (IV.20(d), as `cut.price_face`), with its certified band (IV.21) restricted to the support when it carries one, so
    the pricing on the face certifies the same charge; else the family resolved on it, or the fixed charge restricted
    (as `from_expected_counts` prices a mask)."""
    if resolved.cut:
        scale = None if resolved.log_scale is None else np.asarray(resolved.log_scale)[kept]
        band = None if resolved.band is None else resolved.band.restricted(kept)  # IV.21's band rides along
        return Resolved(resolved.values[kept], True, None, log_values=resolved.logs[kept],
                                log_scale=scale, band=band)
    return resolve(resolved.family if resolved.family is not None else resolved.values[kept], G)


def _readings(g: Any, log_base: np.ndarray, A: sp.csr_matrix, U: np.ndarray, zeta: np.ndarray,
              pi: np.ndarray):
    """The closest law's rows, two ways, the first whose pricing meets the conditions is installed:
    the formula at the multipliers (the named law of `P_b·e^{−ζ·a}`, whose
    expected uses conserve flow by construction — what keeps a nearly closed cyclic component exact), then the
    rows of the expected uses, `U(p)/U(R)` (what keeps a law of astronomically spread sizes exact).
    A tree system at the multipliers that the floats cannot decide (`Undecided`: on a heavy-tailed law
    the multipliers sit within `10⁻¹⁰` of zero and its certification may not settle) skips the first."""
    log_weight = log_base - A.T @ zeta
    try:
        potentials = log_least_solution(g, log_weight)
    except Undecided:
        potentials = np.full(len(g.rules), np.inf)
    if np.all(np.isfinite(potentials)):
        yield np.exp(log_weight + g.C_sparse @ potentials - potentials[g.prod_rule]), potentials
    yield U / common.row_sum(g, U)[g.prod_rule], pi


def _report(base: Any, priced: Any, conditions: tuple, A: sp.csr_matrix, b: np.ndarray,
            zeta: np.ndarray, pi: np.ndarray, log_base: np.ndarray, peeled: Peel) -> ClosestLaw:
    """Re-read the installed pricing: conditions met, the exponential form, the divergence; lift the
    uses and the shares to the base's skeleton."""
    g = priced.grammar
    P = common.output(priced)
    U = _uses(g, P)
    values = A @ U
    scale = np.maximum(np.abs(b) + np.abs(A) @ U, TINY)  # each condition against its own size
    for c, v, sc in zip(conditions, values, scale):
        miss = {"<=": v - c.bound, ">=": c.bound - v, "==": abs(v - c.bound)}[c.sense]
        if miss > MATCH * sc:
            raise SolveFailed(f"the answer misses the condition {c!r} by {miss:.3g} in floating point")
    log_ratio = common.log_output(priced) - log_base
    residual = log_ratio + A.T @ zeta - g.C_sparse @ pi + pi[g.prod_rule]
    whole, kept = base.grammar, peeled.kept
    removed = np.ones(len(whole.productions), dtype=bool)
    removed[kept] = False
    dropped = common.row_sum(whole, np.where(removed, common.output(base), 0.0))[[whole.rule_index(R) for R in g.rules]]
    # 𝒟(U⋆): U(p)/U(R) is P⋆(p|R)
    divergence = float(common.row_sum(g, U) @ common.row_divergence(g, common.log_output(priced), log_base, dropped))
    room = b - values  # a condition with room keeps no multiplier (VI.31(e)): else a closer law meets them
    for c, z, d, sc in zip(conditions, zeta, room, scale):
        if abs(d) > MATCH * sc and abs(z * d) > MATCH * (1.0 + abs(divergence)):
            raise SolveFailed(f"the answer meets the condition {c!r} with room {abs(d):.3g} at the multiplier {z:.3g}, so "
                              "it is not the closest law")
    uses_whole = np.zeros(len(whole.productions))
    uses_whole[kept] = U
    if peeled.chain:
        shares = _closed_shares(whole, g, kept, priced.shares.array)
        masked = tuple(p.key for p, m in zip(whole.productions, shares) if m == 0.0)
    else:
        shares, masked = priced.shares.array, ()
    return ClosestLaw(
        priced=priced,
        conditions=conditions,
        multipliers=tuple(float(z) for z in zeta),
        potentials=g.rule_map(pi),
        uses=whole.production_map(uses_whole),
        values=tuple(float(v) for v in values),
        divergence=divergence,
        stationarity_residual=float(np.max(np.abs(residual))),
        base=base,
        shares=whole.production_map(shares),
        masked=masked,
        pruned=tuple(g.pruned) if peeled.chain else (),
        kept=kept,
        chain=peeled.chain,
        slackness=float(zeta @ room),
    )


def _closed_shares(whole: Any, G: Any, kept: np.ndarray, support: np.ndarray) -> np.ndarray:
    """The closed share vector on `whole` whose mask pricing is the pricing of `support` on `G` (I.D13,
    I.24; the GIVEN policy of `Mask` read backwards): the support's rows rescaled from `k_R` to `n_R`,
    zero at the masked productions of the rules `G` keeps, equal shares at the orphans."""
    shares = np.ones(len(whole.productions))
    reached = np.zeros(len(whole.rules), dtype=bool)
    reached[[whole.rule_positions[name] for name in G.rules]] = True
    shares[reached[whole.prod_rule]] = 0.0
    rule = whole.prod_rule[kept]
    shares[kept] = support * (whole.n[rule] / G.n[G.prod_rule])
    return shares


# -- the duality gap (VI.31(h)) ----------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class DualityGap:
    """A share vector `m̂` checked against the conditions at multipliers `ζ` (VI.31(h)).

    - `multipliers`: the `ζ_i` read (signed as `ClosestLaw.multipliers`; a wrong sign within
      `SIGN_SLACK` read as zero).
    - `log_total`: `ln Z_ζ(s)`, the tree total from the start at the weights `P_b(p|R)·e^{−Σ_i ζ_i a_i(p)}`
      (`+inf` where certified infinite); `log_total_bound`: `ln b(s) ≥ ln Z_ζ(s)`, certified (I.33(d)).
    - `dual_value`: `dual(ζ) = −ln Z_ζ(s) − Σ_i ζ_i ā_i ≤ KL_s(μ ‖ P_b)` for every law `μ` meeting the
      conditions ((i)); `dual_bound`: `−ln b(s) − Σ_i ζ_i ā_i ≤ dual(ζ)`, rounded down.
    - `divergence`: `𝒟(t^{m̂}_s) = KL_s(P_m̂ ‖ P_b)`.
    - `gap`: `g = 𝒟(t^{m̂}_s) − dual(ζ)`: `KL_s(P_m̂ ‖ P_b) ≤ KL_s(μ ‖ P_b) + g` for every law `μ` meeting the
      conditions, and `KL_s(P_m̂ ‖ P⋆) ≤ g` when `meets` ((ii)); `gap_bound`: `g_b = 𝒟(t^{m̂}_s) + ln b(s) +
      Σ_i ζ_i ā_i ≥ g`, certified (`𝒟(t^{m̂}_s)` from the checked bracket of the answer's solve, rounded up; `+inf`
      where that bracket is not to be had), which may stand for `g` throughout. Below zero it says that `m̂` lies
      closer to the base than every law meeting the conditions: `m̂` then misses them, by no more than `meets` allows.
    - `slackness`: `Σ_i ζ_i (ā_i − a_i·t^{m̂}_s)`; equal to `g` when `P_m̂` is the named law of the weights
      ((iii)); `values`: `a_i·t^{m̂}_s` per condition; `meets`: whether `t^{m̂}_s` meets the conditions (to a
      relative `MATCH` of each condition's size).
    """

    conditions: tuple[Condition, ...]
    multipliers: tuple[float, ...]
    values: tuple[float, ...]
    meets: bool
    log_total: float
    log_total_bound: float
    dual_value: float
    dual_bound: float
    divergence: float
    gap: float
    gap_bound: float
    slackness: float

    def __str__(self) -> str:
        met = "meets the conditions" if self.meets else "does NOT meet the conditions"
        if self.meets and self.gap_bound < 0:
            met += " up to rounding only, and lies closer to the base than any law that meets them exactly"
        return (f"duality gap {self.gap:.6g} nats (certified bound {self.gap_bound:.6g}); the answer {met}\n"
                f"  divergence from the base {self.divergence:.6g}, dual value {self.dual_value:.6g} "
                f"(certified lower bound {self.dual_bound:.6g}), slackness {self.slackness:.6g}")


def duality_gap(answer: Any, base: Any, conditions: Any, multipliers: Any, charge: Any = None) -> DualityGap:
    """Check a pricing `answer` (any share vector on the base's skeleton) against `conditions` at
    `multipliers` (VI.31(h)); see `DualityGap` for what the numbers bound.

    `base` is the base law (a bare `Grammar` means its unit base, as in `count_conditions`);
    `multipliers` one per condition, signed as `ClosestLaw.multipliers` (`≥ 0` on `<=`, `≤ 0` on `>=`,
    free on `==`). The conditions are read at `charge` (default: the base's own, as `count_conditions`
    reads them). One certified solve of the tilted tree system, restricted to what the start reaches,
    and one expected-uses solve; no row is edited and the tilted law is not installed.
    """
    if isinstance(base, Grammar):
        base = base.unit_base()
    conditions = _as_list(conditions)
    g = base.grammar
    if common.skeleton(answer.grammar) != common.skeleton(g):
        raise InvalidArgument("the answer and the base must be pricings of one skeleton "
                              "(VI.31(h) reads m̂ and P_b on G)")
    gamma = (base.resolved_charge if charge is None else resolve(charge, g)).values
    A, b = _matrix(conditions, g, gamma)
    zeta = _signed(multipliers, conditions)
    s = g.start_index

    # Σ_i ζ_i ā_i, with its rounding bracket (a k-term dot product)
    zb = float(zeta @ b)
    zb_err = float(dot_error(len(b)) * (np.abs(zeta) @ np.abs(b)))
    zb_hi = up(zb + zb_err)

    # the tilted tree system: ln a_p = ln P_b(p|R) − Σ_i ζ_i a_i(p), its float value and an upward rounding
    log_base = common.log_output(base)
    At = A.T.tocsr()
    lc = log_base - At @ zeta
    lc_err = dot_error(np.diff(At.indptr) + 1) * (np.abs(log_base) + abs(At) @ np.abs(zeta))
    with np.errstate(invalid="ignore"):
        lc_up = np.where(np.isfinite(lc), up(lc + lc_err), lc)
    log_Z = float(certified_least_solution(g, lc, targets=[s]).log[s])
    log_b = float(certified_least_solution(g, lc_up, targets=[s]).upper[s])

    P = common.output(answer)
    U = _uses(g, P)
    values = A @ U
    # 𝒟(t^{m̂}_s) (VI.31(a))
    divergence = float(common.row_sum(g, U) @ common.row_divergence(g, common.log_output(answer), log_base))
    slackness = float(zeta @ (b - values))
    scale = np.maximum(np.abs(b) + abs(A) @ U, TINY)
    misses = {"<=": values - b, ">=": b - values, "==": np.abs(values - b)}
    meets = all(misses[c.sense][i] <= MATCH * scale[i] for i, c in enumerate(conditions))

    if log_Z == np.inf:  # Z_ζ(s) certified infinite: the bound says nothing
        dual, gap = -np.inf, np.inf
    else:
        dual = -log_Z - zb
        gap = divergence - dual
    if log_b == np.inf:
        dual_bound, gap_bound = -np.inf, np.inf
    else:
        t = up(log_b + zb_hi)  # ≥ ln b(s) + Σ ζ ā
        dual_bound = float(down(-t))
        try:  # 𝒟(t^{m̂}_s) from above: the checked bracket of the answer's solve
            divergence_bound = divergence_bracket(answer, base)[1]
        except Undecided:
            divergence_bound = np.inf
        gap_bound = float(up(max(divergence_bound, divergence) + t))
    return DualityGap(
        conditions=conditions,
        multipliers=tuple(float(z) for z in zeta),
        values=tuple(float(v) for v in values),
        meets=bool(meets),
        log_total=log_Z,
        log_total_bound=log_b,
        dual_value=float(dual),
        dual_bound=dual_bound,
        divergence=divergence,
        gap=float(gap),
        gap_bound=gap_bound,
        slackness=slackness,
    )


def _signed(multipliers: Any, conditions: tuple[Condition, ...]) -> np.ndarray:
    """The multipliers as an array, one per condition, on the side of zero VI.31(h) reads (`ζ ≥ 0` on
    the `≤` form): a wrong sign within `SIGN_SLACK` of the largest is read as zero, beyond it refused."""
    try:
        zeta = np.atleast_1d(np.array(multipliers, dtype=float))  # one number is one condition's
    except (TypeError, ValueError):
        zeta = np.zeros(0)
    if zeta.shape != (len(conditions),) or not np.all(np.isfinite(zeta)):
        raise InvalidArgument(f"give one finite multiplier per condition ({len(conditions)}); got {multipliers!r}")
    sign = np.array([{"<=": 1.0, ">=": -1.0, "==": 0.0}[c.sense] for c in conditions])
    wrong = sign * zeta < 0
    if np.any(wrong):
        tolerance = SIGN_SLACK * max(1.0, float(np.max(np.abs(zeta))))
        bad = [i for i in np.flatnonzero(wrong) if abs(zeta[i]) > tolerance]
        if bad:
            i = bad[0]
            raise InvalidArgument(f"the multiplier {zeta[i]:+.6g} of {conditions[i]!r} has the wrong sign "
                                  "(≥ 0 on <=, ≤ 0 on >=; VI.31(h) reads ζ ≥ 0 on the ≤ form)")
        zeta[wrong] = 0.0
    return zeta


# -- helpers ----------------------------------------------------------------------------------------


def _matrix(conditions: tuple[Condition, ...], g: Any, gamma: np.ndarray) -> tuple[sp.csr_matrix, np.ndarray]:
    """The conditions' coefficients `a_i(p)` (sparse, rows) and bounds `ā_i`."""
    A = sp.vstack([sp.csr_matrix(c.coefficients(g, gamma)) for c in conditions], format="csr")
    return A, np.array([c.bound for c in conditions], dtype=float)


def _as_list(conditions: Any) -> tuple[Condition, ...]:
    items = as_conditions(conditions)
    if not items:
        raise InvalidArgument("give at least one count condition")
    return items
