"""Certified decisions under sampling: import, refuse as supercritical, or abstain (G43; VI.D12, VI.11–VI.13).

An *environment* is an external law `Q^env` seen only through samples. What the program observes is the
number of expansions `cnt(R)` at each rule and the count `cnt(p)` of each production, from either

- the *complete-parse protocol*: `N` complete derivations of `Q^env` (hypothesis: `Q^env` terminates almost
  surely; the protocol cannot detect a supercritical environment), or
- the *capped protocol*: an external generator of `Q^env` driven expansion by expansion, at most `v_cap`
  expansions per derivation, truncated derivations keeping their counts (no hypothesis on `Q^env`).

With probability `≥ 1 − δ_conf`, simultaneously for every visited `R` and `p`, `|cnt(p)/cnt(R) − Q^env(p|R)| ≤
rad_R` with `rad_R = √(ln(2 n_tot cnt(R) (cnt(R)+1)/δ_conf) / (2 cnt(R)))`, `n_tot = Σ_R n_R`, and `rad_R = ∞` at
`cnt(R) = 0` (VI.11). The *box* `𝔹_R` is the set of probability rows within `rad_R` of the frequencies. The
*corner operators* are `Φ^up(x)(R) = max_{q∈𝔹_R} Σ_p q_p γ_x(p)` and `Φ^dn` (min), with
`γ_x(p) = γ(p) + Σ_S c_p(S) x(S)`, and the corner matrices `M_up[R,S] = max_{q∈𝔹_R} Σ_p q_p c_p(S)`, `M_dn`
(min); each is a fractional knapsack per row, solved exactly by a sort (VI.12). On the box event:

- **Import (VI.13(i), margin).** A vector `u > 0` with `Φ^up(u) ≤ u` certifies that `Q^env` is subcritical with
  expected charges `Γ̄^γ_{Q^env} ≤ u` and `ρ(M_{Q^env}) ≤ 1 − γ_min/max_R u(R)` (`γ_min = min γ`). `u` is found from the
  matrix arm `u = (I − M_up)⁻¹ d_up` (valid when `ρ(M_up) < 1`, since `Φ^up(x) ≤ d_up + M_up x`), then
  tightened by iterating `Φ^up`, which keeps `Φ^up(u) ≤ u`. The environment then enters exactly as the
  share vector the chart reads off its frequencies (`import_probabilities`), with the bracket `[Φ^dn^k(0), u]` on its
  expected charges and the enclosure of its share vector `χ_γ⁻¹(Q^env)` (VI.12, below).
- **Refuse (VI.13(ii), capped protocol only).** On a cyclic component `K`, a positive `u` and `g > 1` with
  `M_dn u ≥ g u` on `K` certify `ρ(M_{Q^env}) > 1`: `u` extended by zero off `K` is nonnegative, not
  zero, and has `M_dn u ≥ g u` at every rule. The environment fails to terminate with positive
  probability from the rules of `K` and from every rule that reaches one of them through productions of
  positive probability, and it has no share vector at any charge. The test has
  false-positive probability at most `δ_conf` uniformly over every `Q^env` with `ρ ≤ 1`.
- **Abstain (VI.13(iii)).** Neither arm fires; the band closes as `min_R cnt(R) → ∞`, with no rate.

**The share enclosure (VI.12, last clause).** Interval propagation of the share map
`𝔪_x[q](p) = n_R q_p γ_x(p) / Σ_{p′} q_{p′} γ_x(p′)` over the rows `q ∈ 𝔹_R` and the values `x` in the
bracket `[(Φ^dn)^k(0), u]` encloses `χ_γ⁻¹(Q^env)` (VI.12, `PricedGrammars.Book.ChapterVI.expectedChargeCorner_transfer_of_rowsInBox`: the Lean `shareEnclosureDn`,
`shareEnclosureUp` are the infimum and supremum of that map over the box and the bracket). Each
`γ_x(p)` is bracketed by `[γ_{x_lo}(p), γ_{x_hi}(p)]` (monotone in `x`), and the share bound at each
production is a linear-fractional program over the box row: `λ` is an upper bound exactly when
`max_{q∈𝔹_R} [(n_R − λ) q_p γ_{x_hi}(p) − λ Σ_{p′≠p} q_{p′} γ_{x_lo}(p′)] ≤ 0`, and a lower bound when the mirror
program (`γ_{x_lo}(p)`, the others at `γ_{x_hi}`) is `≥ 0`. The candidate `λ` is found by Dinkelbach's iteration
in floats (each step a fractional knapsack, the threshold row of at most `n_R` sorted patterns) and then
CERTIFIED: the knapsack's maximum is bounded above by its LP dual, `μ + Σ_{w_j ≥ μ} (w_j − μ) high_j + Σ_{w_j < μ}
(w_j − μ) low_j` at any `μ` (weak duality), evaluated with every step rounded up, and `λ` is widened outward until
that check passes (`n_R` and `0` are the fallbacks, always valid). The bracket's lower end is the iteration of
`Φ^dn` from `0` with every step rounded down (`Φ^dn` is monotone). The interval propagation reads the
`γ_x(p)` of one row independently, so the enclosure CONTAINS the exact `[shareEnclosureDn, shareEnclosureUp]`;
it is not claimed to equal it.

**At a component-supplied charge** (a cut pricing, VI.12's last sentence) `Φ^up`, `Φ^dn` and the
expected charges they bracket are read on `G_cut` (the cut arm, IV.20(d)): `γ_x(p) = γ(p) +
Σ_{S∈C(R)} c_p(S) x(S)`, so the bracket is on the cut pricing's `Γ̄^cut`; the radius bound is taken
per component, each with its own least charge (I.13(c) on `G_cut`; `ρ` on `G` is the largest
component radius, I.22). The refusal arm reads the corner matrices' diagonal blocks, which are the
same on `G` and on `G_cut`. An imported environment enters as the share vector the chart of `G_cut`
reads off it AT THE FROZEN CHARGE OF `G` (VI.13(i); stated in `PricedGrammars.Book.ChapterVI.expectedChargeMargin_certificate` at `cut = true`: "`Q^env` then
enters as `χ_γ⁻¹(Q^env)`" with `γ` the charge `G` is admissible at, the chart that of `G_cut`): the frequencies are
checked as IMPORT checks a law (support, finishing, subcriticality) and read, as I.27 reads every
import, on their preconditioned support `G_Q` only (rules never visited are orphans, pruned); `G_Q` is
priced at the frozen charge restricted to it, at the share vector its cut's chart reads off the
frequencies (`cut.price_on_support`; IV.20(d) where the support splits a component). Only that share
vector is installed. It is NOT IMPORT's reading at a component family, which solves a new base on
the law's support: where an unseen production changes the variety below a rule, that base's charge
differs from the frozen one.

The box and its corner operators live in `estimation.corners`, the share enclosure in `estimation.enclosure`;
this module holds the decision and re-exports both.

## Implements
G43 (certified decisions under sampling); VI.D12, VI.11 (the box), VI.12 (corner operators;
at a component-supplied charge on `G_cut`; the share enclosure, `Decision.share_lower`, `share_upper`),
VI.13(i)–(iii); `corner_operators` hands the corner operators and matrices of VI.12 to the caller
(`CornerOperators`: `phi_up`, `phi_dn`, `M_up`, `M_dn`, the lower bracket, the margin test, the share
enclosure; VI.12, VI.12′: `PricedGrammars.Book.ChapterVI.expectedChargeCorner_transfer_of_rowsInBox`, `PricedGrammars.Book.ChapterVI.expectedChargeCornerDn_attained`). The lexical clause (VI.10: at a lexical rule the plug-in reproduces the token frequencies
at any charge, an unseen token being a mask) is a property of `PlugIn` and is tested there.

## Scope
VI.13(i)'s "checked with outward-rounded radii" is done with a-priori bounds and outward `nextafter`
steps, not exact rational arithmetic (`certify`'s method): the radii are rounded up and
the box's ends outward; `Φ^up(u) ≤ u` is checked with `Φ^up(u)` bounded above (the float greedy fill's
slack and the dot products' rounding); the matrix arm is a Collatz–Wielandt vector on `M_up` rounded up
(`Matrix.spectralRadius_le_of_mulVec_le`, carried to the law by
`PricedGrammars.CertifiedFlag.spectralRadius_le_of_cornerUp_le`); the flag is a Collatz–Wielandt vector `v > 0`,
`M_dn v ≥ g v`, `g > 1`, on `M_dn` rounded down
(`PricedGrammars.CertifiedFlag.one_lt_spectralRadius_of_mul_le_mulVec`).
A case the floats cannot settle abstains. The share enclosure is certified as described above (a share
bound the floats cannot check falls back to `0` or `n_R`). Under the capped protocol no correction is applied: VI.11's box holds there with no
hypothesis on the environment's law, uniformly in the data-dependent visit counts. A verdict "import" needs every
rule the observed support references to have been visited (else it abstains).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import chart, systems
from ..certify import FinitenessCertificate, certify_radius, down, up
from ..charge import resolve
from ..cut import count_charge, price_on_support
from ..errors import GrammarError, InvalidArgument, Refused, WrongType
from ..grammar import Grammar, NamedArray
from ..moves.inputs import read_grammar, rule_vector
from ..priced import PricedGrammar, price
from ..sample import whole_number
from .corners import Box, _corner_bound, _Corners, _lower_operator, _upper_operator, require_box, visit_box
from .enclosure import share_enclosure

__all__ = ["Box", "CornerOperators", "Decision", "corner_operators", "decide", "share_enclosure", "visit_box"]

PROTOCOLS = ("capped", "complete")
VERDICTS = ("import", "refuse", "abstain")
MARGIN = 1e-9  # the supersolution `u` is inflated by this before its outward-rounded check (slack, not a tolerance)
TIGHTENING_STEPS = 60
BRACKET_STEPS = 60


@dataclass(frozen=True, eq=False)
class Decision:
    """The three-way decision on an environment.

    `verdict` is "import", "refuse" or "abstain"; `reason` says why in plain words. For "import",
    `priced` is the frequencies read off by the chart, `expected_charge_upper` the certified
    vector `u ≥ Γ̄^γ_{Q^env}` (with `expected_charge_lower` its bracket from below) and `radius_bound =
    1 − γ_min/max u ≥ ρ(M_{Q^env})`, and `share_lower ≤ χ_γ⁻¹(Q^env) ≤ share_upper` the certified share
    enclosure of VI.12 (at a cut pricing, read off by the chart of `G_cut` at the frozen charge). For
    "refuse", `radius_lower = g > 1` is the certified lower bound on
    `ρ(M_{Q^env})`, on `component`. `box` and `delta` are what the decision rests on; `certificate` is
    the Collatz–Wielandt vector of the arm that fired (`certify.FinitenessCertificate`: for "import" on `M_up`
    rounded up, for "refuse" on `M_dn` rounded down).
    """

    verdict: str
    reason: str
    delta: float
    protocol: str
    box: Box
    priced: PricedGrammar | None = None
    expected_charge_upper: NamedArray | None = None
    expected_charge_lower: NamedArray | None = None
    radius_bound: float | None = None
    radius_lower: float | None = None
    component: tuple[str, ...] = ()
    certificate: FinitenessCertificate | None = None
    share_lower: Any = None
    share_upper: Any = None


def decide(
    grammar: Grammar,
    counts: Any,
    charge: Any = None,
    delta: float = 0.05,
    protocol: str = "capped",
) -> Decision:
    """Import, refuse as supercritical, or abstain on an environment seen through production counts (G43).

    `counts` is `cnt(p)` per production (`{(rule, i): n}`, `{rule: [n…]}`, an array, or `Counts`), the
    expansions the samples applied; `charge` a data charge (default the step charge); `delta` the
    confidence level; `protocol` "capped" (the flag arm is available) or "complete" (only the margin
    arm: a complete-parse sample cannot detect a supercritical environment).
    """
    grammar = read_grammar(grammar)
    if protocol not in PROTOCOLS:
        raise InvalidArgument(f"protocol must be one of {PROTOCOLS}, got {protocol!r}")
    resolved = resolve(charge, grammar)
    gamma, cut = count_charge(resolved)  # at a component-supplied charge, E and F on G_cut (VI.12)
    box = visit_box(grammar, counts, delta)
    up_c = _Corners(grammar, gamma, box, maximise=True, cut=cut)
    dn = _Corners(grammar, gamma, box, maximise=False, cut=cut)
    base = dict(delta=float(delta), protocol=protocol, box=box)

    found = _margin_vector(up_c)
    if found is not None:
        return _import(grammar, charge, gamma, box, dn, found[0], base, resolved, found[1])
    if protocol == "capped":
        flag = _supercritical_component(grammar, dn)
        if flag is not None:
            g, rules, cert = flag
            return Decision(
                "refuse",
                f"the environment is supercritical: on rule(s) {', '.join(rules)} the lower corner matrix "
                f"has a positive vector u with M_dn u >= {g:.6g} u, so its mean matrix has spectral radius above one with probability "
                f">= {1 - delta:g}; it fails to terminate and has no share vector at any charge",
                radius_lower=g, component=rules, certificate=cert, **base,
            )
    return Decision(
        "abstain",
        "neither arm fires: the box admits a subcritical and a supercritical environment, "
        "or the floats cannot separate the two, or a rule was never visited; more expansions at the least visited rule narrow it"
        + ("" if protocol == "capped" else " (the complete-parse protocol has no refusal arm)"),
        **base,
    )


# -- the two arms -------------------------------------------------------------------------------------------


def _margin_vector(up_c: _Corners) -> tuple[np.ndarray, FinitenessCertificate] | None:
    """`u > 0` with `Φ^up(u) ≤ u` (VI.13(i)), checked under outward rounding, with the matrix arm's
    certificate (`M_up` rounded up, `ρ ≤ bound < 1` by a Collatz–Wielandt vector: `certify.certify_radius`,
    `Matrix.spectralRadius_le_of_mulVec_le` on `M_up`, carried to the law by
    `PricedGrammars.CertifiedFlag.spectralRadius_le_of_cornerUp_le`); None when either does not check."""
    M = up_c.matrix()
    parts = systems.blocks(up_c.g)
    cert = certify_radius(_corner_bound(up_c, M, True), parts=parts)
    if not cert.finite:
        return None
    try:
        u = systems.resolvent_solve(M, up_c.charge_row(), parts=parts)
    except np.linalg.LinAlgError:
        return None
    if not np.all(np.isfinite(u) & (u > 0)):
        return None
    for _ in range(TIGHTENING_STEPS):  # Φ^up(u) <= u, and Φ^up is monotone: the iterates stay supersolutions
        u = np.minimum(u, up_c.operator(u))
    u = u * (1.0 + MARGIN)
    return (u, cert) if np.all(_upper_operator(up_c, u) <= u) else None


def _supercritical_component(grammar: Grammar, dn: _Corners) -> tuple[float, tuple[str, ...], FinitenessCertificate] | None:
    """`(g, rules, cert)` with a positive `v` on a cyclic component and `M_dn v ≥ g v`, `g > 1`
    (VI.13(ii)), checked on `M_dn` rounded down (`certify.certify_radius`, the lower Collatz–Wielandt
    form: `PricedGrammars.CertifiedFlag.one_lt_spectralRadius_of_mul_le_mulVec`)."""
    M = _corner_bound(dn, dn.matrix(), False)
    parts = systems.blocks(grammar)
    for comp, block in zip(grammar.condensation, systems.diagonal_blocks(M, [np.sort(b) for b in parts])):
        if not comp.cyclic:
            continue
        cert = certify_radius(block)
        if cert.infinite:
            return cert.bound, tuple(grammar.rules[k] for k in sorted(comp.rules)), cert
    return None


def _import(grammar: Grammar, charge: Any, gamma: np.ndarray, box: Box, dn: _Corners, u: np.ndarray, base: dict,
            resolved: Any, cert: FinitenessCertificate | None = None) -> Decision:
    lower = np.zeros(len(u))
    for _ in range(BRACKET_STEPS):  # (Φ^dn)^k(0), every step rounded down: a certified lower end (VI.12)
        lower = _lower_operator(dn, lower)
    # the share enclosure on the bracket (VI.12's last clause); at a cut pricing on each component's scale
    share_lo, share_hi = share_enclosure(grammar, gamma, box, lower, u, cut=bool(resolved.cut))
    if resolved.cut:  # per component, each with its own least charge (I.13(c) on G_cut; I.22)
        r = grammar.prod_rule
        bound = max(float(up(1.0 - down(gamma[np.isin(r, comp.rules)].min() / up(u[list(comp.rules)].max()))))
                    for comp in grammar.condensation)
        if resolved.log_values is not None:  # u and its bracket back on the absolute scale (float views)
            scale = np.zeros(len(grammar.rules))
            scale[r] = np.asarray(resolved.log_scale)
            with np.errstate(under="ignore"):
                u, lower = u * np.exp(scale), lower * np.exp(scale)
    else:
        bound = float(up(1.0 - down(gamma.min() / up(u.max()))))  # outward (VI.13(i))
    # a rule never visited has no row
    rows = {R: box.frequency[grammar.prod_rule == k] for k, R in enumerate(grammar.rules) if box.visits[k] > 0}
    try:
        if resolved.cut:  # VI.13(i): read off by the chart of G_cut at the frozen charge of G, not a new base
            priced = _enter_at_frozen_charge(grammar, resolved, rows)
        else:
            priced = grammar.import_probabilities(rows, charge)
    except (GrammarError, Refused) as err:
        return Decision(
            "abstain",
            f"the margin certifies a subcritical environment (rho <= {bound:.6g}) but its frequencies "
            f"cannot be read as a law on the visited rules: {err}",
            **base,
        )
    return Decision(
        "import",
        f"the environment is subcritical with probability >= {1 - base['delta']:g}: "
        f"rho <= {bound:.6g}, expected charge of the start at most {u[grammar.start_index]:.6g}",
        priced=priced,
        expected_charge_upper=grammar.rule_map(u),
        expected_charge_lower=grammar.rule_map(lower),
        radius_bound=bound,
        certificate=cert,
        share_lower=grammar.production_map(share_lo),
        share_upper=grammar.production_map(share_hi),
        **base,
    )


def _enter_at_frozen_charge(grammar: Grammar, resolved: Any, frequency: dict[str, np.ndarray]) -> PricedGrammar:
    """`χ_γ⁻¹(Q̂)` at the frozen charge `γ` of `G` (VI.13(i), `PricedGrammars.Book.ChapterVI.expectedChargeMargin_certificate` at `cut = true`), read as I.27
    reads every import: on the preconditioned support `G_Q` only.

    `Q̂` is checked as IMPORT checks a law (`chart.import_law`: rows where visited), the exact import
    only (a productive and subcritical support); rules the start never visits under `Q̂` are orphans, pruned (I.27(a)).
    `G_Q` is then priced at `γ` restricted to it (no new base is solved, unlike IMPORT at a component
    family), at the share vector the chart of `G_Q`'s own cut reads off `Q̂` (`cut.price_on_support`;
    IV.20(d) where `G_Q` splits a component of `G`). Only shares are installed; the output is `Q̂` on
    `G_Q`.
    """
    G_Q, kept, _, law = chart.import_law(grammar, frequency)  # exact only: a table that is not safe is refused
    with np.errstate(divide="ignore"):
        log_law = np.log(law)
    return price_on_support(price(grammar, resolved), G_Q, kept, log_law)


@dataclass(frozen=True, eq=False)
class CornerOperators:
    """The corner transfer of VI.12 and VI.12′ on a box `𝔹` (VI.12, VI.12′): the per-row fractional knapsacks over the
    box rows, at the charge `gamma` (on `G_cut` at a component-supplied charge, `cut`).

    - `phi_up(x)(R) = max_{q∈𝔹_R} Σ_p q_p γ_x(p)`, `phi_dn(x)` the min (`γ_x(p) = γ(p) + Σ_S c_p(S) x(S)`): monotone,
      and `phi_dn ≤ Φ_{Q} ≤ phi_up` pointwise for every law `Q` with its rows in the box;
    - `M_up[R, S] = max_{q∈𝔹_R} Σ_p q_p c_p(S)`, `M_dn` the min, each attained by a row of the box;
    - `lower_bracket(k) = (phi_dn)^k(0) ≤ Γ̄^γ_Q` for a subcritical `Q` in the box, every `k`;
    - `is_upper(u)`: whether `phi_up(u) ≤ u` (then `Γ̄^γ_Q ≤ u` for every `Q` in the box);
    - `share_enclosure(lower, upper)`: the certified share bounds of the interval propagation of `𝔪_x[q]` over the
      box and `lower ≤ x ≤ upper`, which hold `χ_γ⁻¹(Q)` when `x` brackets `Γ̄^γ_Q`.
    A vector `x`, `u`, `lower` or `upper` is an array over rules or `{rule: value}` naming every rule. Floats as
    computed (the certified, outward-rounded reading is `decide`'s)."""

    grammar: Grammar
    gamma: np.ndarray
    box: Box
    cut: bool
    _up: Any
    _dn: Any

    def phi_up(self, x: Any) -> np.ndarray:
        """The upper corner operator at `x`: per rule, the largest `Σ_p q_p γ_x(p)` over the box row."""
        return self._up.operator(rule_vector(self.grammar, x, "x"))

    def phi_dn(self, x: Any) -> np.ndarray:
        """The lower corner operator at `x`: per rule, the least `Σ_p q_p γ_x(p)` over the box row."""
        return self._dn.operator(rule_vector(self.grammar, x, "x"))

    @property
    def M_up(self) -> np.ndarray:
        """The matrix of the largest `Σ_p q_p c_p(S)` over the box row of `R`, dense."""
        return self._up.matrix().toarray()

    @property
    def M_dn(self) -> np.ndarray:
        """The matrix of the least `Σ_p q_p c_p(S)` over the box row of `R`, dense."""
        return self._dn.matrix().toarray()

    def lower_bracket(self, k: int) -> np.ndarray:
        """`(phi_dn)^k(0)`."""
        x = np.zeros(len(self.grammar.rules))
        for _ in range(whole_number(k, "k")):
            x = self.phi_dn(x)
        return x

    def is_upper(self, u: Any) -> bool:
        """Whether `phi_up(u) ≤ u` with `u ≥ 0` (a margin vector, VI.13(i))."""
        u = rule_vector(self.grammar, u, "u")
        return bool(np.all(u >= 0) and np.all(self.phi_up(u) <= u))

    def share_enclosure(self, lower: Any, upper: Any) -> tuple[np.ndarray, np.ndarray]:
        """`(lower, upper)` bounds on the shares of every law of the box whose solved charge lies in `[lower,
        upper]`."""
        return share_enclosure(self.grammar, self.gamma, self.box, rule_vector(self.grammar, lower, "the lower bracket"),
                               rule_vector(self.grammar, upper, "the upper bracket"), cut=self.cut)


def corner_operators(grammar: Grammar, box: Box, charge: Any = None) -> CornerOperators:
    """The corner operators `Φ^up`, `Φ^dn` and the corner matrices `M_up`, `M_dn` of VI.12 on `box` (from
    `visit_box`), at `charge` (default the step charge; a component-supplied charge reads them on
    `G_cut`, IV.20(d)) — VI.12, VI.12′. The objects `decide` reads, handed to the caller: a measurement of the box,
    nothing installed."""
    grammar = read_grammar(grammar)
    if not isinstance(box, Box):
        raise WrongType(f"corner_operators reads a Box (visit_box), not {type(box).__name__}")
    require_box(grammar, box)
    resolved = resolve(charge, grammar)
    gamma, cut = count_charge(resolved)
    gamma = np.array(gamma, dtype=float)
    return CornerOperators(grammar, gamma, box, bool(cut), _Corners(grammar, gamma, box, maximise=True, cut=cut),
                           _Corners(grammar, gamma, box, maximise=False, cut=cut))
