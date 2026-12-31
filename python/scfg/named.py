"""NAMED LAW: a law named by a weight table, installed as the share vector the chart reads off it (I.D21, I.35).

A *weight table* is a nonnegative number `ω(p)` at every production, given here by its logarithms
(`-inf` for a zero weight): a formula in pricing coordinates (the step charge's `x`, `e^{−θγ}`), or a
pricing's output raised to a power or multiplied with another's. It NAMES a law; nothing here edits a
probability. The named law `Q_ω` is the reading of the table (the normalised law
of the weighted grammar `ω`),

    Q_ω(p|R) = ω(p) Π_S Z_ω(S)^{c_p(S)} / Z_ω(R),        Z_ω(R) = Σ_{τ∈Der(R)} Π_{u∈τ} ω(p_u),

and the program installs only the share vector `χ_γ^{-1}(Q_ω)` the chart reads off it at the
charge in force (I.D12): probabilities are output only, no operation edits a probability
row, and a law named by a property enters by the chart. `install_named_law` is the one way every named law of
the package enters (through the chart, by I.35's theorem); its four steps each rest on a shipped Lean statement:

1. *The normaliser* `Z_ω` is the certified least solution of the tree system `Z = T_ω(Z)`
   (`systems.certified_least_solution`): the tree total is a fixed point of the tree step
   (`PricedGrammars.TreeSystem.treeStep_treeTotal`) and lies below every checked real post-fixed
   point (`PricedGrammars.TreeSystem.treeTotal_le_ofReal_of_postfixed`). Refused as "normaliser
   infinite" where it is certified infinite (I.35(a) needs it finite; PricedGrammars.Book.ChapterI.namedLaw_normalizable), and as "normaliser
   zero" where a rule has no derivation of positive weight (I.35(e)'s hypothesis).
2. *The rows* are `ln ω(p) + Σ_S c_p(S) ln Z_ω(S) − ln Z_ω(R)`
   (`PricedGrammars.Skeleton.namedRows_apply`); they give every derivation the mass
   `Π ω / Z_ω(R)` (`PricedGrammars.Skeleton.prob_namedRows`) and are a proper law
   (`PricedGrammars.NamedLaw.normalizable`, I.35(a)).
3. *The size verdict.* With `ω > 0` and `Z_ω` finite, four statements are equivalent
   (`PricedGrammars.NamedLaw.sizeTotal_ne_top_tfae`, I.35(c)): the size-weighted total is
   finite from every rule; `Q_ω` is subcritical; `Z_{xω}` is finite for some `x > 1`; the tree system at
   `xω` has a real post-fixed point for some `x > 1`. The verdict is certified as a Collatz–Wielandt vector checked
   under outward rounding: first by a checked post-fixed point at an `x > 1` (`size_verdict`: the certified least solution
   at `xω`, whose upper brackets are a post-fixed point checked under outward rounding); failing that —
   a law too close to critical for any `x − 1` the floats resolve — by the chart's own sign check of
   `Q_ω`, a Collatz–Wielandt vector `M v ≤ c v`, `c < 1` (`chart.log_read_off`, the second item). A law
   neither certifies is refused as "infinite expected size" (I.35(f) is the witness that a finite
   normaliser is not enough; PricedGrammars.Book.ChapterI.witness_doubleStayExitGraph_chart_ne_namedRows) — or `Undecided` when the floats cannot tell.
4. *The shares* are read off `Q_ω` by the chart in logarithms
   (`chart.log_read_off`): at every positive charge exactly one share vector prices to it
   (`PricedGrammars.NamedLaw.door`, I.35(b); on the cut skeleton at a frozen charge, its last
   clause, I.22).

*Zero weights* (I.35(e)). A table with zeros names a law on its support: `install_named_law` restricts
the grammar to the productions of positive weight, preconditioned at the start (`Grammar.restricted`,
I.D13, I.23(b)), refuses when a rule the start reaches has no derivation of positive weight, and reads
the shares on that support skeleton (`PricedGrammars.NamedLaw.door_nonneg`; the normaliser on
the support is the full grammar's, `PricedGrammars.TreeSystem.treeTotal_maskSub`). The share vector
returned is one of the support skeleton (`InstalledNamedLaw.grammar`, `.kept`), never a zero share.

The parts are also offered one by one: `log_tree_total` and `log_named_rows` for a caller that reads the rows
of a named law and installs them another way (a structure change's `Law()` policy, also through the chart), and
`size_verdict`.

## Implements
I.D21 (weight table, named law, support), I.35(a)–(c), (e) (the installable named law, its size verdict and the support
skeleton; (f) is the refusal's witness); the Collatz–Wielandt-vector verdicts, checked under
outward rounding.

## Scope
Floating point; every finite and infinite verdict is certified (`systems`, `polycert`, `certify`). A
caller may hand in the least solution of the same system it already certified (`solution=`, e.g.
the escort's and the maximum-entropy law's certificates at a margin above their abscissae of
convergence); the helper
then reads it instead of solving again. At most `SIZE_TRIES` values of `x > 1` are tried, the first at
`x − 1 = min(1, (1 − r)²/4)` with `r` the certified radius of the tree system's Jacobian (the square-root
law of a fixed point near its fold: an implementation choice), each next one `SIZE_SHRINK` times closer to
one, none below `MIN_STEP`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

import numpy as np

from .errors import InvalidArgument, NotProductive, Refused, SolveFailed, Undecided
from .grammar import Grammar
from .systems import LeastSolution, certified_least_solution

SIZE_TRIES = 3  # values of x > 1 tried for the post-fixed point (implementation choice)
SIZE_SHRINK = 16.0  # each next x − 1 is this many times smaller (implementation choice)
MIN_STEP = 1e-12  # an x − 1 below this is not tried: the floats cannot place the tree system there


@dataclass(frozen=True)
class SizeVerdict:
    """How the named law's finite expected size was certified (I.35(c),
    `PricedGrammars.NamedLaw.sizeTotal_ne_top_tfae`).

    `route` is `"post-fixed point"` (a checked post-fixed point of the tree system at `x ω`, `x > 1`),
    `"subcritical law"` (the chart's Collatz–Wielandt vector for `Q_ω`) or `"theorem"` (not checked here: the
    caller's bridge lemma proves it, and the chart's sign check is defensive); `x` the factor of the
    first route (None otherwise); `cite` the Lean statement the caller names for the third."""

    route: str
    x: float | None = None
    cite: str | None = None


@dataclass(frozen=True, eq=False)
class NamedLaw:
    """A weight table's named law on `grammar` (the support skeleton when the table has zeros): the
    weights' logarithms, the certified normaliser `log_tree_total` (`ln Z_ω` and its brackets), the rows
    `log_rows` (`ln Q_ω`), and the size verdict (None until certified)."""

    grammar: Grammar
    log_weights: np.ndarray
    log_tree_total: LeastSolution
    log_rows: np.ndarray
    size: SizeVerdict | None


@dataclass(frozen=True, eq=False)
class InstalledNamedLaw:
    """What `install_named_law` returns: the named law, the log-shares `ln χ_γ^{-1}(Q_ω)` on its
    grammar, and `kept`, the positions in the input grammar of that grammar's productions (None when
    no weight is zero, so the grammar is the input's)."""

    law: NamedLaw
    log_shares: np.ndarray
    kept: np.ndarray | None

    @property
    def grammar(self) -> Grammar:
        """The grammar the law is installed on."""
        return self.law.grammar


def _log_table(grammar: Grammar, log_weights: np.ndarray, what: str) -> np.ndarray:
    """A weight table's logarithms as an array of its own: finite, or `-inf` for a zero weight."""
    log_w = np.array(log_weights, dtype=float)
    if log_w.shape != (len(grammar.productions),):
        raise InvalidArgument(f"{what}: a weight table is given by {len(grammar.productions)} logarithms, one per "
                              "production")
    for k in np.flatnonzero(np.isnan(log_w) | np.isposinf(log_w))[:1]:
        raise InvalidArgument(f"{what}: the log-weight of production {grammar.productions[k].key} is {log_w[k]}: a "
                              "weight is a finite non-negative number (its logarithm finite, or -inf for zero)")
    return log_w


def log_tree_total(grammar: Grammar, log_weights: np.ndarray, what: str = "the named law",
                   solution: LeastSolution | None = None, zero: str = "refuse") -> LeastSolution:
    """`ln Z_ω`, the certified least solution of the tree system at the weights (step 1).

    Refused as "normaliser infinite" (PricedGrammars.Book.ChapterI.namedLaw_normalizable) where certified infinite; with `zero="refuse"` as
    "normaliser zero" where a rule has no derivation of positive weight (`zero="allow"` leaves `-inf`
    there, for a caller that reads only rows at rules with a positive normaliser). Where the floats
    cannot tell finite from infinite — a tree system within rounding of critical, as at I.35(f)'s
    witness — `Undecided` names both readings.
    """
    if solution is None:
        try:
            solution = certified_least_solution(grammar, log_weights)
        except Undecided as err:
            raise Undecided(f"{what}: infinite expected size or normaliser infinite, within rounding: the tree "
                            f"system is critical or too close to critical for the floats to place (I.35(c), (f)): "
                            f"{err}", err.certificate, err.spectral_radius) from err
    L = solution.log
    if np.any(np.isposinf(L)):
        rules = [grammar.rules[k] for k in np.flatnonzero(np.isposinf(L))]
        raise Refused(f"{what}: normaliser infinite at rule(s) {', '.join(rules[:8])}: the sum of the weights "
                      "over the derivations diverges, so no law is named (I.35(a))")
    if zero == "refuse" and np.any(np.isneginf(L)):
        rules = [grammar.rules[k] for k in np.flatnonzero(np.isneginf(L))]
        raise Refused(f"{what}: normaliser zero at rule(s) {', '.join(rules[:8])}: no derivation of positive "
                      "weight (I.35(e) needs one from every rule)")
    return solution


def log_named_rows(grammar: Grammar, log_weights: np.ndarray, log_Z: np.ndarray,
                   rows: np.ndarray | None = None) -> np.ndarray:
    """`ln Q_ω(p|R) = ln ω(p) + Σ_S c_p(S) ln Z(S) − ln Z(R)` at the productions `rows` (all when None)
    (step 2; `PricedGrammars.Skeleton.namedRows_apply`). Sparse: one product of the
    reference matrix with `ln Z`; a zero weight or a child of zero normaliser gives `-inf`."""
    log_weights = np.asarray(log_weights, dtype=float)
    C, rule_of = grammar.C_sparse, grammar.prod_rule
    with np.errstate(invalid="ignore"):
        if rows is None:
            return log_weights + C @ log_Z - log_Z[rule_of]
        return log_weights[rows] + C[rows] @ log_Z - log_Z[rule_of[rows]]


def size_verdict(grammar: Grammar, log_weights: np.ndarray, solution: LeastSolution,
                 x: float | None = None) -> SizeVerdict | None:
    """A checked post-fixed point of the tree system at `x ω` for some `x > 1` (step 3), or None.

    The certified least solution at `x ω` is finite exactly when its upper brackets form a post-fixed
    point checked under outward rounding (each component's bracket reads the brackets below), so
    `Z_{xω}` is finite (`PricedGrammars.TreeSystem.treeTotal_le_ofReal_of_postfixed`) and the
    size-weighted total is finite from every rule (`PricedGrammars.NamedLaw.sizeTotal_ne_top_tfae`).
    `x` given: that factor alone; else up to `SIZE_TRIES` factors from the certified radius of the
    Jacobian at `Z_ω` (see the module's Scope). None is no verdict, not a refusal.
    """
    if x is not None:
        tries = [float(x)] if x > 1 else []
    else:
        radius = solution.radius
        if np.any(np.isnan(radius)):  # a component whose radius below one is not certified
            return None
        r = float(np.max(radius, initial=0.0))
        step = min(1.0, (1.0 - r) ** 2 / 4)
        tries = [1.0 + step / SIZE_SHRINK ** k for k in range(SIZE_TRIES) if step / SIZE_SHRINK ** k >= MIN_STEP]
    for factor in tries:
        try:
            at_x = certified_least_solution(grammar, np.asarray(log_weights, dtype=float) + np.log(factor))
        except (Undecided, SolveFailed):
            continue
        if not np.any(np.isposinf(at_x.log)):  # a zero normaliser stays zero at every x
            return SizeVerdict("post-fixed point", factor)
    return None


def named_law(grammar: Grammar, log_weights: np.ndarray, what: str = "the named law",
              solution: LeastSolution | None = None, size: str | float | None = "check",
              cite: str | None = None) -> NamedLaw:
    """The named law of a strictly positive weight table on `grammar` (steps 1–3).

    `size`: `"check"` tries a checked post-fixed point at an `x > 1` (`size_verdict`; None when none
    checks, the chart's sign check then decides); a number `x > 1` tries that factor alone; `"theorem"` skips the check and records `cite`,
    the bridge lemma that proves the size finite at the caller.
    """
    log_weights = _log_table(grammar, log_weights, what)
    sol = log_tree_total(grammar, log_weights, what, solution)
    rows = log_named_rows(grammar, log_weights, sol.log)
    if size == "theorem":
        verdict = SizeVerdict("theorem", cite=cite)
    elif size == "check" or size is None:
        verdict = size_verdict(grammar, log_weights, sol)
    else:
        verdict = size_verdict(grammar, log_weights, sol, x=float(size))
    return NamedLaw(grammar, log_weights, sol, rows, verdict)


def install_named_law(grammar: Grammar, log_weights: np.ndarray, gamma: np.ndarray, *, cut: bool = False,
                      what: str = "the named law", solution: LeastSolution | None = None,
                      size: str | float | None = "check", cite: str | None = None) -> InstalledNamedLaw:
    """The share vector the chart reads off the law named by `ln ω = log_weights` at the
    charge `gamma` (I.35; the four steps of the module doc). Nothing is installed but those shares.

    `gamma` is one charge per production of `grammar`; `cut` reads the chart of the cut skeleton at a
    frozen charge (I.22). `solution`: the certified least solution of the same tree system, when the
    caller has it. `size` and `cite` as in `named_law`. A table with zeros is read on its support
    (I.35(e)): the result's `grammar` and `kept` say where; `solution` is then ignored. A NaN or `+inf`
    log-weight is no weight and is refused (`InvalidArgument`).

    Refusals (`Refused`, reasons first): "normaliser infinite" (PricedGrammars.Book.ChapterI.namedLaw_normalizable), "normaliser zero",
    "infinite expected size" (PricedGrammars.Book.ChapterI.witness_doubleStayExitGraph_chart_ne_namedRows); `Undecided` where the floats cannot tell.
    """
    from . import chart  # chart → finishing → named: imported here, not at the top

    log_weights = _log_table(grammar, log_weights, what)
    gamma = np.array(gamma, dtype=float)
    if gamma.shape != log_weights.shape or not np.all(np.isfinite(gamma) & (gamma > 0)):
        raise InvalidArgument(f"{what}: the charge is one positive finite value per production")
    kept = None
    if np.any(np.isneginf(log_weights)):  # zero weights: the support skeleton (I.35(e))
        try:
            support, kept = grammar.restricted(~np.isneginf(log_weights))
        except NotProductive as err:
            raise Refused(f"{what}: normaliser zero: on the productions of positive weight {err} "
                          "(I.35(e) needs a derivation of positive weight from every rule)") from err
        grammar, log_weights, gamma, solution = support, log_weights[kept], gamma[kept], None
    law = named_law(grammar, log_weights, what, solution, size, cite)
    if not np.all(np.isfinite(law.log_rows)):
        raise Refused(f"{what}: a row probability is not a positive finite number in floating point")
    try:
        log_m = chart.log_read_off(grammar, law.log_rows, gamma, cut=cut)
    except Undecided as err:
        raise Undecided(f"{what}: infinite expected size, or within rounding of it: {err}", err.certificate,
                        err.spectral_radius) from err
    except Refused as err:
        if law.size is None:
            raise Refused(f"{what}: infinite expected size: {err.reason} (I.35(c), (f))",
                          err.spectral_radius) from err
        raise Refused(f"{what}: its expected size is finite ({law.size.route}), but the law is too close to "
                      f"critical for double precision to read through the chart: {err.reason}",
                      err.spectral_radius) from err
    if law.size is None:  # the chart's sign check passed: a Collatz–Wielandt vector for Q_ω (the second item)
        law = replace(law, size=SizeVerdict("subcritical law"))
    return InstalledNamedLaw(law, log_m, kept)
