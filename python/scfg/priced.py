"""PricedGrammar: (skeleton, charge, shares) with the solved charges and the pricing output.

At the fixed point `Γ̄` (see `solve.py`), with `Γ̄(p) = γ(p) + Σ_S c_p(S) Γ̄(S)` the solved charge
through each production, the pricing output is (I.D8)

    P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p)),        M(R, S) = Σ_p P(p|R) c_p(S).

`P` is output only: no method takes a probability as input. A `PricedGrammar` is built by
`Grammar.price`, by `Grammar.import_probabilities` (IMPORT's test) and by the operations; it is never
built from probabilities.

At a family that reads the solution below (IV.D6) the grammar is priced as a *cut pricing* (II.D13): the family's
charge is solved ONCE, on the cut skeleton at the family's frozen share vector (its base; equal shares
unless the family names another, `ComponentCharge.frozen_shares`), and frozen; the grammar is then
priced on the cut skeleton at that frozen charge and the shares asked for (IV.19(a), VII.D3(b)). Then
`cut` is True, the solved charge `Γ̄` is the expected charge of the piece (II.27(a)), `Γ̄(p) = γ(p) + Σ_{S∈C(R)} c_p(S) Γ̄(S)`,
and `P` is the cut law on the full grammar. A re-charge or a share move keeps the cut and the frozen
charge.

## Implements
I.D8 (PRICE); I.32, I.36, G85 (RE-CHARGE, `γ·e^h`);
G2, G7 (proper, strictly positive, subcritical output at every share vector and charge), G5;
I.D4 (the charge of a family that reads the solution below (IV.D6) solved once and frozen), I.22, II.D13 (the cut pricing and its cut
law), IV.19(a), (b) (the frozen charge at any shares; its re-charge); I.D10, I.15(b) (`implied_charge`, the
inverse of the pricing data map, with its share-accounting check).

## Scope
Measurements beyond the mean matrix (entropy, visitation, divergence, ...) delegate to `scfg.measure`;
the tuning moves belong to later layers, and their thin methods are added with them. Sampling delegates
to `sample.py`. `PricedGrammar` carries one thin delegating method per operation of the caller's surface
(ARCHITECTURE §2); `price` and `import_probabilities`, its only constructors, stand beside it.
"""

from __future__ import annotations

import dataclasses
import functools
import inspect
import types
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from . import charge as charges
from . import chart, named, solve, systems
from ._frozen import set_frozen
from .certificate import STOPPING_EPOCHS, Certificate, certify
from .certify import U, certify_radius
from .chart import ImportReport
from .errors import GrammarError, InvalidArgument, Refused, SolveFailed, UnknownName, WrongType
from .grammar import Grammar, LogProductionMap, NamedArray, ProductionMap
from .logsolve import anchored_through, log_sum_exp
from .logsolve import log_read_off as component_read_off
from .maps import float_array, refuse_nan

SOLVED_FIELDS = ("solved_charge", "solved_charge_through", "probabilities", "solution")


@dataclass(frozen=True, eq=False)
class PricedGrammar:
    """A priced grammar (I.D8): grammar, charge `γ`, shares `m`, and the solved `Γ̄`, `Γ̄(·)`, `P`.

    `family` is the charge family the charge came from, or None for a fixed positive charge.
    `imported` is the report of the IMPORT that built it, else None.
    `base` is the `Base` recipe that built it (a grammar at one of the program's own bases), else None;
    a structure change hands such a grammar that base recomputed on the new skeleton.
    `cut` is True for a cut pricing (II.D13): solved on the cut skeleton, drawn on the full grammar.
    `shares` and `probabilities` are `LogProductionMap`s: `.log` holds every value's logarithm, and
    the float view (`.array`, `[key]`) shows a value below the smallest double (`1e-308`, on a deep
    grammar) as `0.0` — it is positive, never drawn by the floats, and every logarithm is read from
    `.log`.
    """

    grammar: Grammar
    family: charges.ChargeFamily | None
    charge: ProductionMap
    shares: ProductionMap
    solved_charge: NamedArray
    solved_charge_through: ProductionMap
    probabilities: ProductionMap
    solution: solve.SolveResult
    imported: ImportReport | None = None
    base: Any = None
    cut: bool = False

    def __getattr__(self, name: str) -> Any:
        """The solved fields of a pricing put off (`price_later`), solved when the first of them is read."""
        if name not in SOLVED_FIELDS or "_later" not in self.__dict__:
            raise AttributeError(f"{type(self).__name__!r} object has no attribute {name!r}", name=name, obj=self)
        solved = self.__dict__["_later"]()
        set_frozen(self, **{field: getattr(solved, field) for field in SOLVED_FIELDS})
        self.__dict__.pop("_later", None)
        return self.__dict__[name]

    def __getstate__(self) -> dict[str, Any]:
        self.solution  # noqa: B018  (a pricing put off is solved before it is stored)
        return dict(self.__dict__)

    @property
    def resolved_charge(self) -> charges.Resolved:
        """This pricing's charge as a `charge.Resolved`: its values (and logs, when held), whether it is
        cut, its family."""
        if not self.cut:
            return charges.Resolved(self.charge.array, False, self.family)
        sol = self.solution
        if sol.log_charge is not None:  # relative to each component's scale: digits kept
            return charges.Resolved(self.charge.array, True, self.family, log_values=sol.log_charge,
                                    log_scale=sol.log_scale[self.grammar.prod_rule], band=sol.charge_band)
        return charges.Resolved(self.charge.array, True, self.family)

    @property
    def productions(self):
        """The productions of the skeleton, `grammar.productions`; each prints as its key and text,
        `Production(('expr', 0): expr "+" term)`."""
        return self.grammar.productions

    def probability(self, rule: str, i: int) -> float:
        """`P(p|R)` for production `i` of `rule`: output of the pricing."""
        return self.probabilities[(rule, i)]

    def mean_matrix(self) -> np.ndarray:
        """`M(R, S) = Σ_p P(p|R) c_p(S)` as an array.

        Rows and columns follow `p.grammar.rules`, the order of `p.solved_charge`: entry
        `[i, j]` is the expected number of children of rule `p.grammar.rules[j]` under a node of
        rule `p.grammar.rules[i]`.
        """
        return systems.mean_matrix(self.grammar, self.probabilities.array)

    def spectral_radius(self) -> float:
        """`ρ(M)`, below one at every share vector and charge (G2, G7)."""
        g = self.grammar
        return systems.spectral_radius(systems.mean_matrix(g, self.probabilities.array, sparse=True),
                                       systems.blocks(g))

    def certificate(self, max_epochs: int = STOPPING_EPOCHS) -> Certificate:
        """The certificates of this pricing (see `Certificate`); `max_epochs` caps the stopping rule."""
        return certify(self, max_epochs)

    # -- operations on (skeleton, charge, shares), each followed by a re-solve ------------------

    def with_shares(self, shares: Any) -> "PricedGrammar":
        """The same skeleton and charge at another share vector, re-solved (warm-started from `Γ̄`).

        A cut pricing keeps its frozen charge and its family (IV.19(a)): nothing is solved again below.
        The charge is held, so how the law answers a share move at one rule is I.39 (`share_transfer`).
        """
        return price(self.grammar, self.resolved_charge, shares, warm_start=self.solved_charge.array)

    def share_transfer(self, p: Any, q: Any, delta: float) -> "PricedGrammar":
        """The share transfer of `δ` from `q` to `p` at their rule `R`, every charge held (I.39): the
        share vector equal to this one off `{p, q}`, with `m′_p = m_p + δ`, `m′_q = m_q − δ`, re-solved
        (`with_shares`). `p`, `q` are two productions `(rule, i)` of one rule; `0 < δ < m_q`.

        What the Lean proves of the result, on every admissible grammar (I.39(a)–(d), the thirteen
        theorems `PricedGrammars.Book.ChapterI.isShareTransfer_chart_receiver_lt` through `PricedGrammars.Book.ChapterI.isShareTransfer_sign_prodChargeFun_sub`),
        with the growth factors `g = Γ̄′/Γ̄` at every rule and production:
        (a) `P′(p|R) > P(p|R)`, `P′(q|R) < P(q|R)`, and every other `r` of `R` has
        `P′(r|R)/P(r|R) = g(R)/g(r)`; (b) when `Γ̄(p) < Γ̄(q)` every solved charge falls or stays,
        strictly exactly at the rules that reach `R` (and at the productions referencing one), when
        `Γ̄(p) > Γ̄(q)` every one rises or stays, and when they are equal `Γ̄′ = Γ̄`, `R`'s row moves by
        `m′_r/m_r` and every other row is unchanged; (c) the largest proportional change is at `R`
        (`g(R)` below, resp. above, every other `g`), and at every other rule `T` a production gains
        probability iff `g(r) < g(T)`, one that cannot reach `R` never gaining when `p` is the
        cheaper; (d) the sign of `Γ̄(p) − Γ̄(q)` is the same after the transfer. Witness W-I.39
        (I.39′): `tests/witnesses/W_I_39.py`. A cut pricing keeps its frozen charge (IV.19(a)), so the
        transfer is one on the cut skeleton at that charge.
        """
        g = self.grammar
        for key in (p, q):
            if not isinstance(key, (tuple, list)):
                raise WrongType(f"share_transfer: a production is named (rule, i), got {key!r}")
            if tuple(key) not in g.production_positions:
                raise UnknownName(tuple(key), g.production_positions, "production in share_transfer")
        ip, iq = g.production_positions[tuple(p)], g.production_positions[tuple(q)]
        if ip == iq or g.prod_rule[ip] != g.prod_rule[iq]:
            raise InvalidArgument(f"a share transfer moves share between two productions of one rule, got {p}, {q}")
        log_m = np.array(self.shares.log, dtype=float)
        m_p, m_q = float(np.exp(log_m[ip])), float(np.exp(log_m[iq]))
        delta = float(float_array(delta, "share_transfer: the share moved, delta"))
        if not 0.0 < delta < m_q:
            raise InvalidArgument(f"a share transfer needs 0 < δ < m_q = {m_q}, got δ = {delta}")
        log_m[ip], log_m[iq] = np.log(m_p + delta), np.log(m_q - delta)
        return price(self.grammar, self.resolved_charge, log_shares=log_m, warm_start=self.solved_charge.array)

    def recharge(self, emphasis: Any) -> "PricedGrammar":
        """RE-CHARGE (G85): the charge becomes `γ·e^h`, the shares held, re-solved.

        `emphasis` is `{(rule, i): h}` (productions not named keep `h = 0`) or an array. A negative
        `h` on ONE production makes it cheaper, so at a rule with at least two productions it is drawn strictly more
        often and every rival in its rule strictly less, and a rule's only production stays at 1 (G85, I.32(a); the other rows follow I.36(a)–(c),
        below). For a general `h` the rows move by self-compensation (I.36): with the growth factors
        `g = Γ̄′/Γ̄` at every rule and production, `P′(q|R)/P(q|R) = g(R)/g(q)`, so a production gains
        probability exactly when its solved charge grew less than its rule's harmonic-mean growth,
        `g(q) < g(R)` (I.36(c)); a uniform cheapening of the productions a derivation uses never lowers
        that derivation's probability (I.32(e)). The result carries a fixed positive charge, not a
        family: its `family` is None (I.8(a)), so a later `with_shares` keeps this charge
        as it is. A cut pricing stays one: `γ_D·e^h` is a positive charge on the cut skeleton (IV.19(b)).

        *Pricing a production out by charge is not masking it (III.16(d)).* Sending `h → +∞` on the
        productions outside a kept set `A` converges to the mask's law only where the kept productions
        leave every rule productive (III.16(a)). At a rule that cannot finish without a priced-out production (the
        set `V_div` of III.16), the solved charges diverge and the rows converge to the pricing of the
        LARGEST fixed point of the limit operator (its charges outside `A`, zero on the kept
        productions): proper, subcritical and strictly positive on every production of such a rule,
        the priced-out ones INCLUDED, and independent of the charges on `A`; `0` is a second fixed point
        of that limit operator, excluded only by the least charge outside `A`. To remove productions,
        use `mask` (I.23), never a large `h`.
        """
        h = chart.per_production(self.grammar, emphasis, "recharge", whole_rows=False)
        h = np.where(np.isnan(h), 0.0, h)  # a production not named
        with np.errstate(under="ignore", over="ignore"):
            factor = np.exp(h)
        if self.cut:  # in logs: the frozen charge may lie below the smallest double
            frozen = self.resolved_charge
            band = None if frozen.band is None else frozen.band.offset(h)
            with np.errstate(under="ignore", over="ignore"):
                spec = charges.Resolved(self.charge.array * factor, True, None,
                                        log_values=frozen.logs + h, log_scale=frozen.log_scale, band=band)
            return price(self.grammar, spec, self.shares, warm_start=self.solved_charge.array)
        with np.errstate(under="ignore", over="ignore"):
            gamma = self.charge.array * factor
        lost = np.flatnonzero(~((gamma > 0) & np.isfinite(gamma)))
        if len(lost):
            k = lost[0]
            raise GrammarError(f"recharge: h = {h[k]:g} at production {self.grammar.productions[k]} takes its charge "
                               f"{self.charge.array[k]:g}·e^h past the range of a double (e^-745 to e^709); keep |h| "
                               "below about 700. A production is removed by `mask`, not by a large h")
        return price(
            self.grammar, gamma, self.shares, warm_start=self.solved_charge.array,
            cut=self.cut,
        )

    # -- safe moves: thin delegates to scfg.moves -------------------------------------------------

    def shrink(self, lam: float, toward: Any = None) -> "PricedGrammar":
        """`m' = (1 − λ) m + λ m⁰`, toward equal shares by default (`moves.shrink`)."""
        from .moves import shrink
        return shrink(self, lam, toward)

    def temper(self, T: float, toward: Any = None) -> "PricedGrammar":
        """The share softmax at temperature `T` (`moves.temper`)."""
        from .moves import temper
        return temper(self, T, toward)

    def escort(self, beta: float) -> "PricedGrammar":
        """The law raised to `β` and renormalised, installed as chart shares (`moves.escort`)."""
        from .moves import escort
        return escort(self, beta)

    def sample(self, n: int | None = None, seed: Any = None, rule: str | None = None):
        """Draw one derivation (`n=None`) or a tuple of `n`, from the start or from `rule`."""
        from . import sample

        return sample.sample(self, n=n, seed=seed, rule=rule)

    # -- structure changes: thin delegates to scfg.structure --------------------------------------
    # Each returns a `Change` (`.priced`, `.record`, `.undo()`). `shares` is a share policy
    # (`scfg.structure.Keep()`, the default, which None stands for here; `Law()`, `Equal()`,
    # `Given(...)`) or a share vector on the new skeleton, read as `Given(...)`. `new_charge` gives the productions a change adds their values
    # under a fixed charge (`StructureChange.apply`). A change of two grammars is `scfg.union`,
    # `scfg.compose`, `scfg.product`.

    def mask(self, productions: Any, shares: Any = None):
        """MASK the productions `[(rule, i), ...]` (or one `(rule, i)`) (`structure.Mask`, I.D13)."""
        from .structure import Mask
        return Mask(productions).apply(self, shares)

    def unmask(self, mask: Any, shares: Any = None):
        """UNMASK what a mask removed, from its `Change` or its record (`structure.Unmask`)."""
        from .structure import Unmask
        record = getattr(mask, "record", mask)
        return Unmask(record).apply(self, shares)

    def lift(self, blocks: Any, shares: Any = None, through: Any = None, new_charge: Any = None):
        """LIFT one block or several (`structure.Lift`, `structure.Block`); `through` is
        the earlier lift (its `Change`) whose lifted productions chain blocks are read through."""
        from .structure import Lift
        return Lift(blocks, through=through).apply(self, shares, new_charge)

    def merge(self, classes: Any = None, names: Any = None, shares: Any = None, ordered: bool = True):
        """MERGE classes of twin rules; the coarsest merge when `classes` is None (`structure.Merge`). Twins have the
        same bodies in order, up to the merge, so the merged grammar spells the same words;
        `ordered=False` compares only how often a body references each class (VII.D6), which may reorder them."""
        from .structure import Merge, coarsest
        change = coarsest(self.grammar, ordered=ordered) if classes is None else Merge(classes, names, ordered)
        return change.apply(self, shares)

    def duplicate(self, rule: str, assignment: Any = "parent", shares: Any = None):
        """DUPLICATE `rule`: by an assignment of its occurrences, or split by a parent-edge feature
        (`"parent"`, `"ref"`) (`structure.Duplicate`, `structure.Split`)."""
        from .structure import Duplicate, Split
        change = Split(rule, assignment) if isinstance(assignment, str) else Duplicate(rule, assignment)
        return change.apply(self, shares)

    def annotate(self, values: Any, shares: Any = None):
        """ANNOTATE rules with latent values, `{rule: count or values}` (`structure.Annotate`)."""
        from .structure import Annotate
        return Annotate(values).apply(self, shares)

    def factor(self, production: Any, moved: Any, shares: Any = None, new_charge: Any = None):
        """FACTOR the references `moved` of `production` through a fresh rule (`structure.Factor`)."""
        from .structure import Factor
        return Factor(production, moved).apply(self, shares, new_charge)

    def group(self, rule: str, members: Any, shares: Any = None, new_charge: Any = None):
        """GROUP the productions `members` of `rule` under a fresh rule (`structure.Group`)."""
        from .structure import Group
        return Group(rule, members).apply(self, shares, new_charge)

    def inline(self, production: Any, ref: int = 0, shares: Any = None, new_charge: Any = None):
        """INLINE the rule at the reference `ref` of `production` (`structure.Inline`)."""
        from .structure import Inline
        return Inline(production, ref).apply(self, shares, new_charge)

    def eliminate_units(self, marked: Any, shares: Any = None, new_charge: Any = None):
        """Inline the marked productions of one reference `[(rule, i), ...]` until none is left (VII.41), as one
        `Change` (its `steps` are the inlinings); refused on a unit cycle (`structure.eliminate_units`)."""
        from .structure import eliminate_units
        return eliminate_units(self, marked, shares, new_charge)

    def constrain(self, automaton: Any, shares: Any = None, new_charge: Any = None,
                  start_states: Any = None, max_productions: int | None = 1_000_000, *, literal: bool = False):
        """CONSTRAIN by a bottom-up automaton (`structure.Constrain`): the product of the grammar with
        the automaton's states, restricted to accepted derivations. `shares=Law()` installs the
        share vector of the law given acceptance; `start_states` restricts the accepting states
        offered; past `max_productions` the construction is refused with the numbers. The constrained grammar has a
        fresh start rule above the old one, so every derivation, and the expected size, counts one node more than in
        this grammar; `Change.back` gives the derivation without it.

        Constraints compose (VII.D25, VII.44): when this grammar's skeleton is the constrained grammar
        `G_𝒜` a CONSTRAIN made through this method (`p.constrain(𝒜).priced`, or any re-pricing of that
        same skeleton: other shares, a re-charge, a move), `automaton` is an automaton `ℬ` of the source
        grammar `G` and is read on `G_𝒜` (`structure.read_on`: each copy read back to its source
        production, the fresh start passing its child's state), exactly as `Constrain(ℬ).apply(change)`
        does. So `p.constrain(𝒜).priced.constrain(ℬ)` is the iterated constraint, which VII.44, VII.44(c) and VII.44(d) state is
        CONSTRAIN by `ProductAutomaton(𝒜, ℬ)` up to the renaming below the fresh roots (the book's theorems
        `PricedGrammars.Book.ChapterVII.evalState_readOn_isAcceptedBy_iff`, `PricedGrammars.Book.ChapterVII.isConstrainRefused_readOn_iff_prod`, `PricedGrammars.Book.ChapterVII.exists_iterStateIso`, `PricedGrammars.Book.ChapterVII.iterated_chartInv_theory`). `literal=True` reads
        `automaton` literally on this grammar's own productions instead (a size window then counts the
        fresh root). A skeleton not made by this method (`Constrain(𝒜).apply(p)`, a grammar typed in) is
        read literally: pass `read_on(ℬ, change)`, or apply `Constrain(ℬ)` to the `Change`. An automaton
        already read on a constrained grammar (a `ReadOn`) is taken as given."""
        from .structure import Constrain, ReadOn, read_on

        product = None if literal or isinstance(automaton, ReadOn) else _constrained_product(self.grammar)
        if product is not None:
            automaton = read_on(automaton, product)
        change = Constrain(automaton, start_states, max_productions).apply(self, shares, new_charge)
        product = getattr(change.record, "product", None)
        if product is not None:
            _note_constrained(change.priced.grammar, product)
        return change

    def acceptance_probability(self, automaton: Any, start_states: Any = None) -> float:
        """`P(accepted)`: the chance a derivation of this law is accepted by `automaton` (VII.29(d))."""
        from .structure import acceptance_probability
        return acceptance_probability(self, automaton, start_states=start_states)

    def depth_limit(self, bound: int, mode: str = "grow", shares: Any = None):
        """DEPTH-LIMIT at `bound` (`structure.DepthLimit`): `mode` "grow" keeps the derivations of height at most
        `bound`, "full" those with every leaf at that height; a leaf production has height one."""
        from .structure import DepthLimit
        return DepthLimit(bound, mode).apply(self, shares)

    def exact_depth_limit(self, bound: int, new_charge: Any = None):
        """This law given height at most `bound` (VII.39): CONSTRAIN by height at `Law()`. A leaf production has
        height one (`Derivation.height`)."""
        from .structure import exact_depth_limit
        return exact_depth_limit(self, bound, new_charge=new_charge)

    def ramped(self, low: int, high: int, mode: str = "grow", shares: Any = None, start_shares: Any = None,
               new_charge: Any = None):
        """The union of the depth limits at `low ≤ K ≤ high` (VII.D14), each at `shares`, under equal
        or given start shares; `scfg.structure.ramped(p, low, high, mixture=...)` averages the depths
        at a named mixture instead."""
        from .structure import ramped
        return ramped(self, low, high, mode, shares, start_shares=start_shares, new_charge=new_charge)

    # -- targets: thin delegates to scfg.target ----------------------------------------------------

    def with_expected_size(self, size: float, charge: Any = None):
        """The law closest to this one (least divergence from it) whose expected size is `size`:
        `count_conditions(self, Expect.total_size() == size)`. Returns a `ClosestLaw` (`.priced`,
        `.multipliers`, `.divergence`); a size this law already has returns it with multiplier 0.

        It sets the mean, and says little about one draw: where a body calls several rules the mean can come from a few
        very large derivations while most stay small. For derivations of about a chosen size use `Drawer.quota`,
        `Drawer.window_own_odds` or `constrain(SizeWindow(a, b), shares=Law())` ("Derivations of a chosen size" in
        docs/GUIDE.md)."""
        from .target import Expect, count_conditions
        return count_conditions(self, [Expect.total_size() == size], charge=charge)

    # -- measurements: thin delegates to scfg.measure ---------------------------------------------

    def visits(self, start: str | None = None):
        """`v_s(R)`, the expected visits to each rule from `start` (`measure.visits`)."""
        from .measure import visits
        return visits(self, start)

    def expected_size(self, start: str | None = None) -> float:
        """`𝔼|τ|` from `start` (`measure.expected_size`)."""
        from .measure import expected_size
        return expected_size(self, start)

    def charge_mean(self):
        """The expected charge per rule, by one linear solve (`measure.charge_mean`). At a cut pricing (the Diversity
        charge) it is that of the whole derivation, and `solved_charge` the mean over the piece in the root's component."""
        from .measure import charge_mean
        return charge_mean(self)

    def charge_variance(self):
        """The variance of the accumulated charge per rule, at a cut pricing too that of the whole derivation
        (`measure.charge_variance`)."""
        from .measure import charge_variance
        return charge_variance(self)

    def entropy(self, start: str | None = None) -> float:
        """`H(s)`, the entropy of the law from `start` in nats (`measure.entropy`)."""
        from .measure import entropy
        return entropy(self, start)

    def diversity(self, start: str | None = None) -> float:
        """`exp H(s)` (`measure.diversity`); `Unrepresentable` past the largest double: read `entropy`."""
        from .measure import diversity
        return diversity(self, start)

    def collision_probability(self, start: str | None = None) -> float:
        """The collision probability `Y_2(s) = Σ_τ P(τ)²` (`measure.collision_probability`)."""
        from .measure import collision_probability
        return collision_probability(self, start)

    def discovery_exponent(self, start: str | None = None) -> float:
        """`β*`, the root of the pressure of the counting sequence (`measure.discovery_exponent`)."""
        from .measure import discovery_exponent
        return discovery_exponent(self, start)

    def stage_certificate(self, x: float, grid: Any = None, source: str = "bracket", start: str | None = None):
        """`cert_Q(x)` of V.19 at the horizon `x`, with `ν(x) ≥ x^{cert}` when some tuple of the grid qualifies
        (`qualifying > 0`) (`measure.stage_certificate`). `source` picks the bounds READ
        (`"bracket"`: the checked bracket's row bounds; `"stored"`: the stored rows); nothing is installed."""
        from .measure import stage_certificate
        return stage_certificate(self, x, grid, source=source, start=start)

    def divergence(self, other: Any, start: str | None = None) -> float:
        """`KL(self ‖ other)`, in nats: the expected log-ratio `ln P_self(τ) / P_other(τ)` over
        derivations drawn from THIS law (`measure.divergence`). Both on one skeleton; `other` may be a
        record carrying a pricing (an `Estimate`, a `Change`)."""
        from .measure import divergence
        return divergence(self, other, start)

    def cross_read(self, charge: Any, start: str | None = None):
        """This law read in the accounting of a second charge (`measure.cross_read`)."""
        from .measure import cross_read
        return cross_read(self, charge, start)

    # -- display ----------------------------------------------------------------------------------

    def __repr__(self) -> str:
        return (
            f"<PricedGrammar start={self.grammar.start!r}: {len(self.grammar.rules)} rules, "
            f"solved charge {self.solved_charge.shown(self.grammar.start)}, "
            f"rho={self.spectral_radius():.4f}>"
        )

    def __str__(self) -> str:
        from .parse import production_text

        g = self.grammar
        head = ("rule", "solved charge", "i", "production", "share", "charge", "through p", "P")
        rows = []
        for name in g.rules:
            for p in g.rule(name):
                rows.append((
                    name if p.index == 0 else "",
                    self.solved_charge.shown(name) if p.index == 0 else "",
                    str(p.index),
                    _clip(production_text(p), 40),
                    f"{self.shares[p.key]:.4f}",
                    self.charge.shown(p.key, ".4g"),
                    self.solved_charge_through.shown(p.key),
                    f"{self.probabilities[p.key]:.4f}",
                ))
        widths = [max(len(r[k]) for r in rows + [head]) for k in range(len(head))]
        lines = ["  ".join(c.ljust(wd) for c, wd in zip(r, widths)).rstrip() for r in [head] + rows]
        summary = f"start {g.start}; spectral radius {self.spectral_radius():.6g}"
        return "\n".join([summary] + lines)


# -- the skeletons CONSTRAIN made through `PricedGrammar.constrain` (VII.D25, VII.44) -------------------

def _note_constrained(grammar: Grammar, product: Any) -> None:
    """Remember that `grammar` is the constrained grammar `G_𝒜` of `product` (an `automaton_product.Product`):
    a note kept with this value and its copies (a grammar typed in with the same productions has none). Only
    the read-back maps are kept (`origin`, `source`)."""
    set_frozen(grammar, _constrained=types.SimpleNamespace(origin=product.origin, source=product.source, grammar=None))


def _constrained_product(grammar: Grammar) -> Any:
    """The read-back view `_note_constrained` kept with `grammar`, or None."""
    return grammar.__dict__.get("_constrained")


def priced_of(source: Any) -> Any:
    """The pricing a value stands for: a `PricedGrammar` as given; the `.priced` of a record that
    carries one (a structure `Change`, an `Estimate`, a `ClosestLaw`, an EM run, ...); anything else
    unchanged (the caller then checks its type)."""
    if isinstance(source, PricedGrammar):
        return source
    inner = getattr(source, "priced", None)
    return inner if isinstance(inner, PricedGrammar) else source


def pricing_of(source: Any, what: str) -> PricedGrammar:
    """The pricing `source` is or carries (`priced_of`), for the function named `what`; `WrongType` when it
    is neither."""
    found = priced_of(source)
    if not isinstance(found, PricedGrammar):
        raise WrongType(f"{what} reads a priced grammar (a Grammar: call .price() first), got {type(source).__name__}")
    return found


def accepts_records(fn):
    """`fn` with every argument that is a record carrying a pricing read as that pricing (`priced_of`):
    how a function that takes a `PricedGrammar` also takes a `Change`, an `Estimate`, a `ClosestLaw`."""
    @functools.wraps(fn)
    def reading_records(*args: Any, **kwargs: Any) -> Any:
        return fn(*(priced_of(a) for a in args), **{k: priced_of(v) for k, v in kwargs.items()})

    return reading_records


_PRICINGS = ("priced", "pricing", "p", "q", "other", "base", "answer")  # the parameters that are a priced grammar


def takes_pricings(function: Callable[..., Any], either: tuple[str, ...] = ()) -> Callable[..., Any]:
    """`function` with a record that carries a pricing read as that pricing (`accepts_records`), and with a wrong
    kind of argument in the place of a priced grammar (`_PRICINGS`) or of a `grammar` refused by a sentence that
    says what to pass. The parameters in `either` read a grammar or a priced grammar."""
    names = tuple(inspect.signature(function).parameters)

    @functools.wraps(function)
    def checked(*args: Any, **kwargs: Any) -> Any:
        for name, value in (*zip(names, args), *kwargs.items()):
            what, hint = None, ""
            if name in either:
                if not isinstance(value, (Grammar, PricedGrammar)):
                    what = "a Grammar or a priced grammar"
            elif name in _PRICINGS and not isinstance(value, PricedGrammar):
                what = "a priced grammar, or a record that carries one"
                hint = ": price it first, grammar.price()" if isinstance(value, Grammar) else ""
            elif name == "grammar" and not isinstance(value, Grammar):
                what = "a Grammar"
                hint = ": pass its .grammar" if isinstance(value, PricedGrammar) else ""
            if what is not None:
                raise WrongType(f"{function.__name__}: {name} is {what}, got a {type(value).__name__}{hint}")
        return function(*args, **kwargs)

    return accepts_records(checked)


def _clip(text: str, width: int) -> str:
    return text if len(text) <= width else text[: width - 1] + "…"


# -- construction ---------------------------------------------------------------------------------


def price(
    grammar: Grammar,
    charge: Any = None,
    shares: Any = None,
    warm_start: Any = None,
    imported: ImportReport | None = None,
    cut: bool = False,
    log_shares: Any = None,
) -> PricedGrammar:
    """SOLVE and PRICE: `Γ̄ = Γ̄_{γ,m}`, `Γ̄(·) = γ + C Γ̄`, `P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p))`.

    `charge`: None (the step charge), a `ChargeFamily`, a fixed positive charge (array or
    `{(rule, i): γ}`) or a `charge.Resolved`; it is read by `charge.resolve`. `shares`: see
    `chart.shares_array`. `warm_start`: a state per rule (array or `{rule: x}`), any nonnegative
    values. `log_shares` gives the share vector by its logarithms instead (an array over productions;
    a share below the smallest double keeps its digits there, `chart.log_read_off`); a pricing's
    own `.shares` passed as `shares` is read the same way. The result's `.shares` and `.probabilities`
    hold the logs (`.log`) beside their float views. A family that reads the solution below (IV.D6) is solved once at
    its frozen share vector on the cut skeleton and frozen
    (`ComponentCharge.resolve`), then the cut skeleton is priced at `shares`; `cut=True` prices the
    cut skeleton at a fixed charge (II.D13).
    """
    resolved = charges.resolve(charge, grammar)
    family, cut = resolved.family, cut or resolved.cut
    m, log_m = _share_vector(grammar, shares, log_shares)
    solved_at = resolved.solution_shares
    same = np.all(m == 1.0) if solved_at is None else (solved_at.shape == m.shape and np.array_equal(solved_at, m))
    result = resolved.solution if same and warm_start is None else None
    if cut:
        return _price_cut(grammar, resolved, family, m, log_m, warm_start, imported, result)
    if result is None:
        result = solve.solve(grammar, resolved.values, m, _warm(grammar, warm_start), cut=cut)
    gamma, solved_charge = result.charge, result.solved_charge
    prod_solved_charge = gamma + grammar.references(cut) @ solved_charge
    r = grammar.prod_rule
    with np.errstate(under="ignore"):
        P = np.minimum(m * solved_charge[r] / (grammar.n[r] * prod_solved_charge), 1.0)  # P ≤ 1 exactly: rounding capped
    log_P = np.minimum(log_m + np.log(solved_charge[r]) - np.log(grammar.n[r]) - np.log(prod_solved_charge), 0.0)
    _require_float_resolution(grammar, P, solved_charge, float(solved_charge.max()))
    return PricedGrammar(
        grammar=grammar,
        family=family,
        charge=grammar.production_map(gamma),
        shares=grammar.log_production_map(log_m, m),
        solved_charge=grammar.rule_map(solved_charge),
        solved_charge_through=grammar.production_map(prod_solved_charge),
        probabilities=grammar.log_production_map(log_P, P),
        solution=result,
        imported=imported,
        cut=cut,
    )


def _share_vector(grammar: Grammar, shares: Any, log_shares: Any = None) -> tuple[np.ndarray, np.ndarray]:
    """The share vector as floats and as logarithms, checked (see `price`)."""
    if isinstance(shares, LogProductionMap):  # a share vector held in logs (a pricing's own `.shares`)
        shares, log_shares = None, shares.log
    if log_shares is None:
        m = chart.shares_array(grammar, shares)
        return m, np.log(m)
    log_m = chart.log_shares_array(grammar, log_shares)
    with np.errstate(under="ignore"):
        return np.exp(log_m), log_m  # the float view: an entry below 1e-308 is 0 here and adds nothing to a row


def price_later(grammar: Grammar, resolved: charges.Resolved, shares: Any) -> PricedGrammar:
    """`price` at a resolved charge on the full skeleton, solved when a solved field is first read: the pricing between
    two steps of one change, whose charge and shares the next step carries on and whose solve nobody may ask for. What
    the solve refuses is refused then."""
    m, log_m = _share_vector(grammar, shares)
    put_off = object.__new__(PricedGrammar)
    set_frozen(put_off, grammar=grammar, family=resolved.family, charge=grammar.production_map(resolved.values),
               shares=grammar.log_production_map(log_m, m), imported=None, base=None, cut=False,
               _later=lambda: price(grammar, resolved, shares))
    return put_off


def _price_cut(grammar, resolved, family, m, log_m, warm_start, imported, result) -> PricedGrammar:
    """A cut pricing (II.D13), solved and read in anchored logarithms (`solve.solve_cut`, `logsolve`).

    Per rule the component's scale `s_C` and anchor `σ`, `v = ln Γ̄ − s_C − σ`; with the anchored
    log through a production, `ln Γ̄(p) − s_C − σ(R)` (from anchored differences only),
    `ln P(p|R) = ln m_p + v(R) − ln n_R − (ln Γ̄(p) − s_C − σ(R))` keeps its digits however large
    the logs grow. The charge, `Γ̄` and `Γ̄(·)` are stored as absolute logs (`.log`, rounded at
    their own size) with their float views (`.array`, 0 below the smallest double). The subcriticality certificate is read on the anchors too.
    """
    if result is None or result.log_solved_charge is None:
        result = solve.solve_cut(grammar, resolved.values, m, _warm(grammar, warm_start),
                                 log_charge=resolved.logs, log_m=log_m, log_scale=resolved.log_scale,
                                 charge_band=resolved.band)
    rel, v, scale, sigma = result.log_charge, result.log_solved_charge, result.log_scale, result.log_anchor
    r = grammar.prod_rule
    anchored_through_log = np.empty(len(rel))
    for piece in systems.pieces(grammar):  # cut references stay within a component
        anchored_through_log[piece.prods] = anchored_through(rel[piece.prods], piece.inside, piece.rule_of,
                                              sigma[piece.rules], v[piece.rules])
    log_P = np.minimum(log_m + v[r] - np.log(grammar.n[r]) - anchored_through_log, 0.0)  # P ≤ 1 exactly
    with np.errstate(under="ignore"):
        P = np.exp(log_P)
    _require_float_resolution(grammar, P, None, float(np.max(scale + sigma + v)), log=True)
    anchor = scale + sigma
    return PricedGrammar(
        grammar=grammar,
        family=family,
        charge=grammar.log_production_map(rel + scale[r]),
        shares=grammar.log_production_map(log_m, m),
        solved_charge=grammar.log_rule_map(anchor + v),
        solved_charge_through=grammar.log_production_map(anchored_through_log + anchor[r]),
        probabilities=grammar.log_production_map(log_P),
        solution=result,
        imported=imported,
        cut=True,
    )


NEAR_CRITICAL = 1000 * np.finfo(float).eps  # the chart's resolution limit (chart.SIZE_LIMIT)
LOG_NEAR_CRITICAL = float(np.log1p(-NEAR_CRITICAL))


TINY = float(np.finfo(float).tiny)  # the smallest normal double: an underflowed probability is below it


def _require_float_resolution(grammar: Grammar, P: np.ndarray, solved_charge: np.ndarray | None, top: float,
                              log: bool = False):
    """Refuse a pricing whose subcriticality the floats cannot certify with room `NEAR_CRITICAL`.

    Mathematically every share vector at every positive charge prices to a subcritical law (G7), so
    this is a limit of float64, not a design refusal: as the shares approach a face of the simplex
    the solved charges grow without bound until `ρ` and `1` cannot be told apart. The check is a
    certificate (`certify.certify_radius`): a vector `u > 0` with `M u ≤ c u`,
    `c < 1 − NEAR_CRITICAL`, under outward rounding, for every mean matrix at least the stored one
    (an underflowed probability is raised to the smallest normal double, so the certified matrix
    dominates the law's). The first candidate is `Γ̄` itself (I.13(c): `M Γ̄ = Γ̄ − d`, so
    `c = 1 − min_R d(R)/Γ̄(R)` at the fixed point); then the resolvent and the Perron vectors per
    component. `top` is the largest solved charge (its log when `log`), for the message. Every
    move that ends in a pricing inherits this check. Returns the certificate.
    """
    # raised to the smallest normal: a dominating matrix to certify, never installed or drawn
    rows = np.where(P > 0, np.maximum(P, TINY), TINY)
    M = systems.mean_matrix(grammar, rows, sparse=True)
    cert = certify_radius(M, LOG_NEAR_CRITICAL, systems.blocks(grammar),
                          candidates=(solved_charge,) if solved_charge is not None else ())
    if cert.finite:
        return cert
    size = f"e^{top:.6g}" if log else f"{top:.3g}"
    rho = cert.float_estimate if cert.undecided else systems.spectral_radius(M, systems.blocks(grammar))
    raise SolveFailed(
        f"the shares are too close to a face of the simplex for float64: the spectral radius "
        f"is {rho:.17g} and no vector certifies it below 1 − {NEAR_CRITICAL:.2g} ({cert.describe()}), with "
        f"solved charge up to {size}; every share vector is safe in exact arithmetic (G7), the floats "
        "cannot tell this one from critical"
    )


def cut_subcriticality_bound(grammar: Grammar, log_P, rel, sigma, v) -> float:
    """`1 − min_R d(R)/Γ̄(R)` (I.13(c); per component, IV.1(c)) at a cut pricing, from its anchored logs:
    `d(R)/Γ̄(R) = Σ_p P(p|R) e^{(ln γ(p) − s_C − σ(R)) − v(R)}`, every term at most `n_R`."""
    r = grammar.prod_rule
    log_d = log_sum_exp(log_P + rel - sigma[r], r, len(grammar.rules))
    with np.errstate(under="ignore"):
        return float(1.0 - np.min(np.exp(log_d - v)))


def import_probabilities(
    grammar: Grammar, probs: Any, charge: Any = None, reading: str = "law"
) -> PricedGrammar:
    """IMPORT (I.27, G51): a safe table read off exactly by the chart, priced on its
    preconditioned support.

    `probs` is `{rule: [v…]}`, `{(rule, i): v}` or an array over productions, read as `reading` says (I.D16:
    "law", a proper law; "frequencies", a weight file whose rows are normalised; "weights", a weighted
    grammar whose weights multiply along a derivation, read through its named law); zero entries mask their
    productions. The table must be safe (`chart.import_law`); any other is refused, the message naming
    `recast` (the rows of its size-tilted reading, imported here exactly) and the window at the caller's
    own odds (`Drawer.window_own_odds`). The result's pricing output equals the law on the support, and
    `result.imported` reports the expected size and what was masked. Only shares are installed.
    """
    family = None if isinstance(charge, charges.Resolved) else charges.family_of(charge)
    # a data charge, a fixed one or one already resolved is checked on `grammar` and read on the support; a
    # component family solves its base on the support and freezes it there (I.D4), and the law is read through
    # the chart of the cut skeleton at that charge (I.22)
    full = None if family is not None and family.cut else charges.resolve(charge, grammar)
    G_Q, kept, report, law = chart.import_law(grammar, probs, reading)
    resolved = family.resolve(G_Q) if full is None else full.restricted(kept)
    gamma, rounding = resolved.values, 0.0
    if resolved.cut:  # against each component's own scale; `rounding` bounds what that moves a share by
        logs = resolved.component_logs(G_Q)
        with np.errstate(over="ignore"):
            gamma = np.exp(logs)
        rounding = 16 * U * (1.0 + float(np.max(np.abs(resolved.logs))) + float(np.max(logs)))
    if np.all(np.isfinite(gamma)):
        priced = price(G_Q, resolved, chart.read_off(G_Q, law, gamma, cut=resolved.cut))
        share_error = chart.share_error_bound(G_Q, law, gamma, cut=resolved.cut)
        share_error = share_error + rounding * (1.0 + share_error)
    else:  # charges further apart within a component than a double spans: read in logs, no error certified
        priced, share_error = price(G_Q, resolved, log_shares=log_read_off(G_Q, np.log(law), resolved)), float("inf")
    residual = float(np.max(np.abs(priced.probabilities.array - law), initial=0.0))
    return dataclasses.replace(priced, imported=dataclasses.replace(report, residual=residual,
                                                                    share_error=share_error))


# -- a law read through the chart at a resolved charge ----------------------------------------------


def log_read_off(grammar: Grammar, log_Q: np.ndarray, resolved: charges.Resolved) -> np.ndarray:
    """The log-shares the chart reads off the law `ln Q = log_Q` at a resolved charge: `chart.log_read_off`, and
    at a cut pricing's charge its reading component by component in logarithms (`logsolve.log_read_off`), since
    a supplied charge can lie below the smallest double. Refused as there where the law is not subcritical."""
    if not resolved.cut:
        return chart.log_read_off(grammar, log_Q, resolved.values)
    chart.log_read_off(grammar, log_Q, np.ones(len(log_Q)), cut=True)  # its refusals: they read the law alone
    return _read_off_in_logs(grammar, log_Q, resolved)


def _read_off_in_logs(grammar: Grammar, log_Q: np.ndarray, resolved: charges.Resolved) -> np.ndarray:
    logs, log_m = resolved.component_logs(grammar), np.empty(len(grammar.productions))
    for piece in systems.pieces(grammar):
        log_m[piece.prods] = component_read_off(logs[piece.prods], piece.inside, log_Q[piece.prods],
                                                grammar.n[piece.rules], piece.rule_of)
    return log_m


def install_named_law(grammar: Grammar, log_weights: np.ndarray, resolved: charges.Resolved, what: str,
                      solution: Any = None) -> named.InstalledNamedLaw:
    """`named.install_named_law` at a resolved charge (I.35): the share vector the chart reads off the law named
    by `ln ω = log_weights`, at a cut pricing's charge in logarithms (`log_read_off`). `solution`: the certified
    least solution of the same tree system, when the caller has it."""
    if not resolved.cut:
        return named.install_named_law(grammar, log_weights, resolved.values, what=what, solution=solution)
    # the law, its certificates and its refusals are the same at every charge: read at the unit one
    installed = named.install_named_law(grammar, log_weights, np.ones(len(grammar.productions)), cut=True, what=what,
                                        solution=solution)
    at = resolved if installed.kept is None else resolved.restricted(installed.kept)
    return dataclasses.replace(installed, log_shares=_read_off_in_logs(installed.grammar, installed.law.log_rows, at))


def _warm(grammar: Grammar, warm_start: Any) -> np.ndarray | None:
    """The caller's warm start as one nonnegative value per rule (a rule a mapping does not name: zero)."""
    if warm_start is None:
        return None
    refuse_nan(warm_start, "warm_start", grammar.rules)
    if isinstance(warm_start, Mapping):
        for name in warm_start:
            grammar.rule_index(name)  # an unknown rule is refused
        warm_start = [warm_start.get(name, 0.0) for name in grammar.rules]
    x = float_array(warm_start, "warm_start")
    if x.shape != (len(grammar.rules),):
        raise InvalidArgument(f"warm_start: expected {len(grammar.rules)} values, one per rule, got shape {x.shape}")
    if np.any(x < 0):
        raise InvalidArgument(f"warm_start: rule {grammar.rules[int(np.argmax(x < 0))]!r} has a negative value")
    return x


# -- the implied charge of share-accounted data (I.D10, I.15(b)) ---------------------------

SHARE_ACCOUNTED_TOLERANCE = 1e-9  # the largest relative miss of the harmonic identity accepted


def implied_charge(grammar: Grammar, gbar_rule: Any, gbar_prod: Any, m: Any) -> ProductionMap:
    """The implied charge `γ_imp(p) = Γ̄(p) − Σ_S c_p(S) Γ̄(S)` of share-accounted data (I.D10; I.15(b)).

    `gbar_rule` is one value per rule (an array or `{rule: v}`), `gbar_prod` one per production (an
    array, `{rule: [...]}` or `{(rule, i): v}`), `m` a share vector. The validity check is I.D10's
    share-accounting, clause by clause: `Γ̄ > 0`, `Γ̄(·) > 0`, `m` a share vector (positive, each row
    summing to `n_R`), the harmonic identity `Γ̄(R) = n_R / Σ_{p∈R} m_p/Γ̄(p)` (to a relative
    `SHARE_ACCOUNTED_TOLERANCE`), and a positive implied charge; a failed clause raises `Refused`
    naming it. On share-accounted data the pricing at `(γ_imp, m)` has exactly these solved
    charges `Γ̄` and `Γ̄(·)` (surjectivity), and the implied charge of any pricing's own data is its
    charge back (injectivity): `(γ, m) ↦ (Γ̄, Γ̄(·), m)` is a bijection with inverse `γ_imp` (I.15(b)).
    The charge is handed back; CHARGE takes it in (`price(charge=…)`, a positive charge).
    """
    productions = tuple(grammar.production_positions)
    x = chart.per_rule(grammar, gbar_rule, "gbar_rule", positive=False)
    through = chart.per_production(grammar, gbar_prod, "gbar_prod")
    shares = chart.per_production(grammar, m, "shares")
    r = grammar.prod_rule
    for values, what in ((through, "gbar_prod"), (shares, "shares")):
        for k in np.flatnonzero(np.isnan(values))[:1]:
            raise InvalidArgument(f"{what}: give a value for every production; missing {productions[k]}")
    if not (np.all(np.isfinite(x)) and np.all(x > 0)):
        raise Refused("not share-accounted: the values Γ̄(R) are not all positive (I.D10)")
    if not (np.all(np.isfinite(through)) and np.all(through > 0)):
        raise Refused("not share-accounted: the values Γ̄(p) are not all positive (I.D10)")
    rows = np.bincount(r, np.where(np.isfinite(shares), shares, 0.0), minlength=len(grammar.rules))
    if not (np.all(np.isfinite(shares)) and np.all(shares > 0)
            and np.allclose(rows, grammar.n, rtol=SHARE_ACCOUNTED_TOLERANCE, atol=0.0)):
        raise Refused("not share-accounted: m is not a share vector (positive, rows summing to n_R) (I.D10)")
    harmonic = grammar.n / np.bincount(r, shares / through, minlength=len(grammar.rules))
    miss = float(np.max(np.abs(harmonic - x) / x))
    if not miss <= SHARE_ACCOUNTED_TOLERANCE:
        raise Refused(f"not share-accounted: the harmonic identity Γ̄(R) = n_R/Σ m_p/Γ̄(p) misses by {miss:.3g} (I.D10)")
    gamma = through - grammar.C_sparse @ x
    if not np.all(gamma > 0):
        raise Refused("not share-accounted: the implied charge is not positive at every production (I.D10)")
    return grammar.production_map(gamma)
