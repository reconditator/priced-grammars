"""Drawing the stage law top-down: per-rule class tables; the door share vector only on request.

The stage law is a draw law of the drawing layer (VII.46(a)): the base's rows given the
subtree's size class, below a start row equal to the member's class law, on the counter skeleton
`G^𝒥` (V.D17) — the rooted labelled copy whose rules are the classes `(R, k)`, `k = 1, …, 𝒥` (`𝒥` the
saturated class, size `≥ 𝒥`), and whose productions are the copies `(p, k_1, …, k_r)` of each
production `p` of `R` with child classes `k_i` and `min(1 + Σ k_i, 𝒥) = k` — drawn and forgotten.
The skeleton is never built: a draw walks the classes a derivation visits and reads, from tables built
once per frontier, the conditional rows there. Its door share vector (V.30(c), the book's theorem `PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`; the
labelled-copy door, `PricedGrammars.LabeledCopy.door_liveRows`) is a theorem's object; this
module forms it only on request, copy by copy (`visit`, `start_row`), never to draw.

**Tables per frontier** (V.30(d): the rows below the start do not depend on the stage).
- `log class mass` `ln p_R(k)`: `P_R(|τ| = k)` for `k < 𝒥`, `P_R(|τ| ≥ 𝒥)` at `k = 𝒥` (the size
  tables, with their tail bounds).
- `suffix tables` per production and reference `j`: the law of the total class count of the
  children `j, j+1, …`, capped at the bucket `≥ 𝒥 − 1` (the counter saturates). Below the bucket they are the
  series the size tables were filled from (`SizeStrata.suffix`), so a class with a finite mass has a row, and the
  row is the one its mass was summed from; the bucket is a sum of the children's masses.
- on the first request, never by a draw: the `other` tables (all children but `j`) the charge recursion
  reads, by capped convolutions, and `copies` `n_{(R,k)}`, the number of copies with positive mass in the row
  of `(R, k)` (the production count of that rule of `G^𝒥`), by the same convolutions over the attainable classes.
- `log class charge` (built on the first request for the door share vector, never by a draw)
  `ln A_R(k) = ln Σ_{τ: class k} P(τ) Γ(τ)` with `Γ` the accumulated charge
  lifted by copying, by the class recursion `A_R[k] = Σ_p P(p|R)[γ(p) C_p[k−1] + Σ_i (A_{S_i} ⋆
  O_{p,i})[k−1]]` (`C_p` the children's total law, `O_{p,i}` the other children's), class by class
  below `𝒥`; the saturated class's expected charges `Γ̄(R, 𝒥) = A_R(𝒥)/p_R(𝒥)` solve the linear
  system `Γ̄_𝒥 = b̃ + M̃ Γ̄_𝒥` over the rules (`M̃(R, S) = M(R, S) p_S(𝒥)/p_R(𝒥)`, `M` the base's mean
  matrix: a saturated child's whole charge enters with the base's mean), component by component.
  Then `Γ̄(R, k) = A_R(k)/p_R(k)` is the expected charge of the rule `(R, k)` of `G^𝒥` under the base's
  conditional rows, which is what the stage pricing's `Γ̄` is (the chart identity, I.21).

**A draw at `(R, k)`**: the row's copies have the base's conditional law `μ(p, k⃗ | R, k) = P(p|R)
Π_i p_{S_i}(k_i) / p_R(k)`; the draw chooses the copy hierarchically from `μ`'s marginals read off the
tables — the production by `P(p|R) C_p[k−1]`, then each child's class given the classes before it. The
root's class is drawn from the start law, the member's class law `q` (the one row that moves between
stages). No share is formed on the way: a row has up to `𝒥^r` copies, and forming their shares is
building `G^𝒥`, which the top-down draw never does. **The door share vector, on request**: with expected charges
`Γ̄(p, k⃗) = γ(p) + Σ_i Γ̄(S_i, k_i)` at the lifted charge it is `m = n_{(R,k)} μ Γ̄(·) / Γ̄(R, k)` (read
off by the chart), whose pricing output `P = m Γ̄(R, k) / (n_{(R,k)} Γ̄(·))` equals `μ` copy for copy (the
chart identity, I.21; the book's theorem `PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`); at the start `m_k = n_* q_k (γ₀ + Γ̄(s, k)) / Γ̄(s*)`
(`start_row`, `start_output`). A recorded draw (`record=True`) forms, for each copy it took, its `μ`,
`m`, `Γ̄`, `Γ̄(·)` and `P` (`Visit`). The materialised skeleton (`counter.py`) is the check on it:
its shares and output must agree copy for copy.

## Implements
V.D16, V.D17, V.30 (G64): the stage law drawn top-down from per-rule size
tables, its door share vector formed only on the copies a recorded draw takes; V.30(b) (the draw is a
derivation of the caller's grammar, node for node); VII.46(a) (the stage law is a draw law).

**Every base, one charge rule.** The charge on `G^𝒥` is the base's own charge LIFTED BY COPYING:
each copy carries its original production's value, the fresh start its content's step value (zero
cost: `1`). For a data family this is the family itself on `G^𝒥` (a copy has its original's
content); for a fixed charge it is its values; for a base at a component-supplied charge (a cut base,
V.D11, e.g. `DiversityBase()`) it is the base's own FROZEN charge, copied — `G^𝒥` is never re-based
and never materialised. The lifted charge is a positive charge on `G^𝒥` (the book's theorem V.30(a), `PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install`: the lifted charge of every
admissible charge is admissible), and for EVERY positive charge on `G^𝒥` exactly one share vector has
chart equal to the stage law (the book's theorem V.30(c), `PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`), so the door share vector read here is that vector at the lifted
charge, and the law drawn is the stage law whatever the base. The base's law `P` is its pricing output (at a cut
base, the cut law on the full grammar, II.D13), which is all the rows below the start read. The
charge, the class solved charges and the shares are read in logarithms (a frozen Diversity charge
reaches `e^{-67,785}` on PL/SQL); `.solved_charge`, `.gamma` and a `Visit`'s floats are views.

## Scope
Every table is held and summed in logarithms: a class far below the smallest double (long linear derivations: the size
law falls geometrically) keeps its digits, and its row is drawn like any other. The masses of the saturated class are
the size tables' best estimates (`SizeTables.resolve_tails`: to a relative `1e-6` from the start). Memory is
`O((rules + Σ_p r_p) · 𝒥)` floats and is refused with the numbers past `max_memory`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from functools import cached_property
from typing import Any

import numpy as np

from .. import flat, systems
from ..charge import DataCharge
from ..counting import SizeTables
from ..derivation import Derivation
from ..draw import pricing_rows
from ..errors import Refused
from ..grammar import ProductionContent
from ..priced import PricedGrammar
from .family import Member

FRESH_CONTENT = ProductionContent(tokens=(), cost=0.0, label=None, ref_count=1)  # the fresh start production
# a convolution entry in doubles below this may miss terms that fell under the smallest double (`2^-1022` each)
SMALLEST_SUM = 1e-280


def _lse(a: np.ndarray, axis: int | None = None):
    if a.size == 0:
        return -np.inf if axis is None else np.full(a.shape[:axis] + a.shape[axis + 1:], -np.inf)
    return np.logaddexp.reduce(a, axis=axis)


def capped_convolution(la: np.ndarray, lb: np.ndarray) -> np.ndarray:
    """The log law of the sum of two independent class counts, capped: `la`, `lb` and the result are
    indexed `0..cap` where the last entry is the bucket `≥ cap`.

    Entries below the bucket are the ordinary convolution, on exponentials shifted by the largest entries
    (`numpy.convolve`); one so small that its terms may have fallen below the smallest double is summed in
    logarithms instead. The bucket is `Σ_a a_a · B(≥ cap − a)` with `B(≥ t)` the suffix sums of `b` (bucket
    included), a sum of positive terms with no cancellation.
    """
    cap = len(la) - 1
    sa, sb = la[:cap], lb[:cap]
    ma, mb = (np.max(sa) if cap else -np.inf), (np.max(sb) if cap else -np.inf)
    out = np.full(cap + 1, -np.inf)
    if cap and np.isfinite(ma) and np.isfinite(mb):
        with np.errstate(divide="ignore"):
            conv = np.convolve(np.exp(sa - ma), np.exp(sb - mb))[:cap]
            out[:cap] = np.log(conv) + ma + mb
        for m in np.flatnonzero(conv < SMALLEST_SUM):
            out[m] = _lse(sa[: m + 1] + sb[m::-1])
    out[cap] = _bucket(la, lb)
    return out


def _bucket(la: np.ndarray, lb: np.ndarray) -> float:
    """The last entry of `capped_convolution`: `a < cap` with `b ≥ cap − a`, and `a` in its bucket with anything."""
    cap = len(la) - 1
    tails_b = np.logaddexp.accumulate(lb[::-1])[::-1]  # ln B(≥ t) for t = 0..cap
    return np.logaddexp(_lse(la[:cap] + tails_b[cap - np.arange(cap)]), la[cap] + tails_b[0])


@dataclass(frozen=True)
class Visit:
    """What a recorded draw read at one node: the class `(rule, k)`, the copy `(p, kvec)`,
    the base's conditional `mu`, the door share `m`, the solved charges `Γ̄` (of the class) and `Γ̄(·)`
    (through the copy), and the pricing output `P = m Γ̄ / (n Γ̄(·))` (equal to `mu`); `log_m`, `log_W`,
    `log_w` keep the digits the float views lose below the smallest double (a frozen component charge)."""

    rule: str
    k: int
    production: int
    kvec: tuple[int, ...]
    mu: float
    m: float
    solved_charge: float
    prod_solved_charge: float
    P: float
    log_m: float = math.nan
    log_solved_charge: float = math.nan
    log_prod_solved_charge: float = math.nan


_CHARGES = frozenset({"log_charge", "log_solved_charge", "solved_charge", "log_solved_charge_saturated",
                      "solved_charge_saturated"})  # the class charges: built on the first request, never by a draw


class ClassTables:
    """The per-rule class tables of a base at frontier `𝒥`, and the draw over them.

    The class charges (`log_charge`, `log_solved_charge`, `solved_charge` and the saturated
    class's) are read only by the door share vector (`visit`, `start_row`, `start_output`) and are
    built on first access; the draw never reads them."""

    def __getattr__(self, name: str) -> Any:
        if name in _CHARGES:
            self._build_charges()
            return self.__dict__[name]
        raise AttributeError(name)

    def __init__(self, base: PricedGrammar, tables: SizeTables, frontier: int, max_memory: float | None = None):
        g = base.grammar
        self.base, self.grammar, self.frontier = base, g, frontier
        self.children = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
        pairs = sum(len(k) for k in self.children)
        # the split tables (suffix, its tails, other, counts: ~6 arrays of 𝒥 per reference, as Python lists of
        # arrays), the class arrays per rule, and the size tables' three size strata to the horizon
        estimate = (8 * frontier * (6 * len(g.rules) + 10 * pairs) + 24 * (tables.horizon + 1) * (len(g.rules) + pairs)
                    + 400 * pairs)
        if max_memory is not None and estimate > max_memory:
            raise Refused(f"the class tables at frontier={frontier} need about {estimate / 2**20:.0f} MiB "
                          f"({len(g.rules)} rules, {pairs} references), past the limit of {max_memory / 2**20:.0f} MiB")
        tables.resolve_tails(frontier)
        self.size_tables = tables
        rows = pricing_rows(base)  # the drawing layer's one read of the pricing output
        self.expected_size = float(systems.expected_sizes(g, rows.array)[g.start_index])
        self.log_P = rows.log  # the pricing's logarithms
        # the lifted charge γ^𝒥 (I.21, PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install): each copy carries its original's value, in logs (a frozen
        # component charge may lie below the smallest double); the fresh start its content's step value
        self.log_gamma = flat.log_law(base.charge)
        self.gamma = base.charge.array  # the float view (0 below the smallest double)
        self.gamma0 = base.family.of(FRESH_CONTENT) if isinstance(base.family, DataCharge) else 1.0
        # ln p_R(k), k = 1..𝒥 (column 0 unused), the saturated class in column 𝒥
        LM = np.full((len(g.rules), frontier + 1), -np.inf)
        LM[:, 1:frontier] = tables.masses.tables[:, 1:frontier]
        LM[:, frontier] = tables.log_mass_tails(frontier, outward=False)  # the class masses: best estimates, not bounds
        self.log_mass = LM
        self._build_split_tables()

    # -- the split tables ---------------------------------------------------------------------------

    def _class_vector(self, S: int) -> np.ndarray:
        """A child's class law as a capped vector over `0..𝒥−1`: index `k < 𝒥−1` is class `k`, the
        bucket `𝒥−1` holds the classes `𝒥−1` and `𝒥` (both `≥ 𝒥−1` for the parent's total)."""
        frontier = self.frontier
        v = np.full(frontier, -np.inf)
        v[1:frontier - 1] = self.log_mass[S, 1:frontier - 1]
        v[frontier - 1] = (np.logaddexp(self.log_mass[S, frontier - 1], self.log_mass[S, frontier]) if frontier >= 2
                           else self.log_mass[S, frontier])
        return v

    def _ones_vector(self, S: int) -> np.ndarray:
        """The attainable classes of a child as a capped count vector (log of 0/1, the bucket counting both)."""
        v = np.where(np.isfinite(self._class_vector(S)), 0.0, -np.inf)
        if self.frontier >= 2:
            both = np.isfinite(self.log_mass[S, self.frontier - 1]) and np.isfinite(self.log_mass[S, self.frontier])
            v[self.frontier - 1] = math.log(2.0) if both else v[self.frontier - 1]
        return v

    def _nothing(self) -> np.ndarray:
        """`δ_0`: the total of no children."""
        delta = np.full(self.frontier, -np.inf)
        delta[0] = 0.0
        return delta

    def _build_split_tables(self) -> None:
        """Per production, `j = 0..r`: the law of the total of the children `j..` (`r`: `δ_0`), and its tails."""
        cap = self.frontier - 1
        series = self.size_tables.masses
        self.suffix: list[list[np.ndarray]] = []
        for p, kids in enumerate(self.children):
            suf = [self._nothing()]
            for j in range(len(kids) - 1, -1, -1):
                total = np.array(series.suffix(p, j)[: cap + 1])  # below the bucket, what the masses were summed from
                total[cap] = _bucket(self._class_vector(kids[j]), suf[-1])
                suf.append(total)
            suf.reverse()
            self.suffix.append(suf)
        # tails of the suffix laws: ln Σ_{m ≥ t} suffix[m], t = 0..𝒥−1 (the bucket included)
        self.suffix_tail = [[np.logaddexp.accumulate(v[::-1])[::-1] for v in suf] for suf in self.suffix]

    def total_law(self, p: int) -> np.ndarray:
        """`ln C_p[m]`: the children's total class law of production `p`, capped (`δ_0` for a leaf)."""
        return self.suffix[p][0]

    # -- the class charges ----------------------------------------------------------------------------

    def _others(self, p: int) -> list[np.ndarray]:
        """Per reference `j` of production `p`, the law of the total of all its children but `j`."""
        kids, suffix, out = self.children[p], self.suffix[p], []
        before = self._nothing()
        for j, S in enumerate(kids):
            out.append(before if j == len(kids) - 1 else suffix[1] if j == 0 else capped_convolution(before, suffix[j + 1]))
            if j < len(kids) - 1:
                before = capped_convolution(before, self._class_vector(S)) if j else self._class_vector(S)
        return out

    @cached_property
    def _pairs(self) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        """The (production, reference) pairs as arrays — child rule and the "other children" law — and each
        production's children's total law: read by the class charges and the saturated moments, never by a draw."""
        frontier = self.frontier
        pair_prod = np.array([p for p, kids in enumerate(self.children) for _ in kids], dtype=np.int64)
        pair_child = np.array([S for kids in self.children for S in kids], dtype=np.int64)
        pair_other = (np.array([o for p in range(len(self.children)) for o in self._others(p)]) if len(pair_prod)
                      else np.zeros((0, frontier)))
        totals = np.array([self.total_law(p) for p in range(len(self.children))])  # productions × 𝒥
        return pair_prod, pair_child, pair_other, totals

    def _build_charges(self) -> None:
        """`ln A_R(k)` for `k < 𝒥` by the class recursion, then `Γ̄(R, 𝒥)` by the linear system
        (on the first request for the door share vector)."""
        g, frontier = self.grammar, self.frontier
        n_rules = len(g.rules)
        LA = np.full((n_rules, frontier + 1), -np.inf)
        log_P_gamma = self.log_P + self.log_gamma
        pair_prod, pair_child, pair_other, totals = self._pairs
        for k in range(1, frontier):
            m = k - 1
            # γ(p) · C_p[m]
            own = log_P_gamma + totals[:, m]
            # Σ_i Σ_{a=1}^{m} A_{S_i}[a] · O_{p,i}[m − a]
            if len(pair_prod) and m >= 1:
                a = np.arange(1, m + 1)
                terms = LA[pair_child[:, None], a[None, :]] + pair_other[:, m - a]
                per_pair = _lse(terms, axis=1)
                per_prod = systems.log_row_sum(per_pair, pair_prod, len(self.children))
                own = np.logaddexp(own, self.log_P + per_prod)
            LA[:, k] = systems.log_row_sum(own, g.prod_rule, n_rules)
        self.log_charge = LA
        self._saturated_charges(pair_prod, pair_child, pair_other, totals)
        self.log_solved_charge = np.full((n_rules, frontier + 1), np.nan)  # ln Γ̄(R, k); NaN where the class is empty
        with np.errstate(invalid="ignore"):
            self.log_solved_charge[:, 1:frontier] = np.where(np.isfinite(self.log_mass[:, 1:frontier]),
                                                               LA[:, 1:frontier] - self.log_mass[:, 1:frontier], np.nan)
        self.log_solved_charge[:, frontier] = self.log_solved_charge_saturated
        with np.errstate(under="ignore"):
            self.solved_charge = np.exp(self.log_solved_charge)  # the float view

    def _saturated_charges(self, pair_prod, pair_child, pair_other, totals) -> None:
        """`Γ̄(R, 𝒥)`: `Γ̄_𝒥 = b̃ + M̃ Γ̄_𝒥`, `b̃_R = b_R / p_R(𝒥)`, `M̃(R,S) = M(R,S) p_S(𝒥) / p_R(𝒥)`; with
        `A_𝒥 = D Γ̄_𝒥` (`D = diag p_S(𝒥)`) this is `A_𝒥 = b + M A_𝒥`, solved in logs (`systems.log_resolvent`)."""
        log_A = self._saturated_log_charge(self.log_gamma, self.log_charge)
        log_t = self.log_mass[:, self.frontier]
        live = np.isfinite(log_t)
        with np.errstate(invalid="ignore"):
            self.log_solved_charge_saturated = np.where(live, log_A - np.where(live, log_t, 0.0), np.nan)
        self.solved_charge_saturated = np.exp(self.log_solved_charge_saturated)

    def _saturated_log_charge(self, log_gamma: np.ndarray, log_charge: np.ndarray) -> np.ndarray:
        """`ln A_R(𝒥) = ln Σ_{τ: |τ| ≥ 𝒥} P(τ) Γ(τ)` for the charge `γ` (`log_gamma`, per production) whose
        class charges below `𝒥` are `log_charge[:, 1:𝒥]`: `A_𝒥 = b + M A_𝒥` with `b_R = Σ_p P(p|R)[γ(p)
        C_p(≥ 𝒥−1) + Σ_i Σ_{a<𝒥} A_{S_i}[a] O_{p,i}(≥ 𝒥−1−a)]`, the base's mean matrix `M` (subcritical),
        every term a sum of positives in logarithms (`systems.log_resolvent`)."""
        pair_prod, pair_child, pair_other, totals = self._pairs
        g, frontier = self.grammar, self.frontier
        n_rules = len(g.rules)
        bucket = totals[:, frontier - 1]
        b = self.log_P + log_gamma + bucket  # γ(p) · C_p(≥ 𝒥−1)
        if len(pair_prod):
            # child i at class a < 𝒥, the others at total ≥ 𝒥−1−a: O_{p,i}(≥ 𝒥−1−a); a ≥ 1
            other_tails = np.logaddexp.accumulate(pair_other[:, ::-1], axis=1)[:, ::-1]  # ln O(≥ t)
            a = np.arange(1, frontier)
            t = np.maximum(frontier - 1 - a, 0)
            terms = log_charge[pair_child[:, None], a[None, :]] + other_tails[:, t]
            per_pair = _lse(terms, axis=1)
            per_prod = systems.log_row_sum(per_pair, pair_prod, len(self.children))
            b = np.logaddexp(b, self.log_P + per_prod)
        log_b = systems.log_row_sum(b, g.prod_rule, n_rules)
        live = np.isfinite(self.log_mass[:, frontier])
        return systems.log_resolvent(g, self.log_P, np.where(live, log_b, -np.inf))

    def mean_size_saturated(self) -> float:
        """`𝔼[|τ| | |τ| ≥ 𝒥]` from the start, read off the tail itself: `A_s(𝒥) / P_s(|τ| ≥ 𝒥)` with
        `A_R(𝒥) = Σ_{|τ| ≥ 𝒥} P(τ) |τ|` the saturated class charge of the unit charge `γ ≡ 1` (whose class
        charge below `𝒥` is `k p_R(k)`: every derivation of class `k < 𝒥` has `k` nodes), by the same
        linear system as `Γ̄(R, 𝒥)` — sums of positives in logarithms, never a difference of totals, so
        it keeps the tail tables' relative accuracy however small `P(|τ| ≥ 𝒥)` is."""
        if getattr(self, "_log_size_saturated", None) is None:
            frontier = self.frontier
            log_size = np.full_like(self.log_mass, -np.inf)
            k = np.arange(1, frontier)
            log_size[:, 1:frontier] = np.log(k)[None, :] + self.log_mass[:, 1:frontier]
            self._log_size_saturated = self._saturated_log_charge(np.zeros_like(self.log_P), log_size)
        s, frontier = self.grammar.start_index, self.frontier
        log_t = self.log_mass[s, frontier]
        if not np.isfinite(log_t):
            return float(frontier)
        return max(math.exp(self._log_size_saturated[s] - log_t), float(frontier))  # a size in the class is at least 𝒥

    # -- the door share vector, on request ------------------------------------------------------------

    @cached_property
    def _count_total(self) -> list[np.ndarray]:
        """Per production, the log number of the attainable class assignments of its children, by their capped total."""
        out = []
        for kids in self.children:
            total = self._nothing()
            for S in reversed(kids):
                total = capped_convolution(self._ones_vector(S), total)
            out.append(total)
        return out

    def copies(self, R: int, k: int) -> int:
        """`n_{(R,k)}`: the number of copies with positive mass in the row of `(R, k)`."""
        frontier = self.frontier
        total = -np.inf
        for p in np.flatnonzero(self.grammar.prod_rule == R):
            cs = self._count_total[p]
            total = np.logaddexp(total, cs[k - 1] if k < frontier else cs[frontier - 1])
        return int(round(math.exp(total))) if np.isfinite(total) else 0

    def log_mu(self, R: int, k: int, p: int, kvec: tuple[int, ...]) -> float:
        """`ln μ(p, k⃗ | R, k) = ln P(p|R) + Σ_i ln p_{S_i}(k_i) − ln p_R(k)`."""
        return float(self.log_P[p] + sum(self.log_mass[S, ki] for S, ki in zip(self.children[p], kvec))
                     - self.log_mass[R, k])

    def log_through(self, p: int, kvec: tuple[int, ...]) -> float:
        """`ln Γ̄(p, k⃗)`, `Γ̄(p, k⃗) = γ(p) + Σ_i Γ̄(S_i, k_i)`: the solved charge through the copy."""
        terms = [self.log_gamma[p]] + [self.log_solved_charge[S, ki] for S, ki in zip(self.children[p], kvec)]
        return float(np.logaddexp.reduce(terms))

    def through(self, p: int, kvec: tuple[int, ...]) -> float:
        """`Γ̄(p, k⃗) = γ(p) + Σ_i Γ̄(S_i, k_i)` (the float view of `log_through`)."""
        return math.exp(self.log_through(p, kvec))

    def visit(self, R: int, k: int, p: int, kvec: tuple[int, ...]) -> Visit:
        """The door share at the copy and the pricing output it yields (`P = m Γ̄/(n Γ̄(·)) = μ`), formed
        in logarithms on request: `ln m = ln n + ln μ + ln Γ̄(·) − ln Γ̄`."""
        log_mu = self.log_mu(R, k, p, kvec)
        log_solved_charge = float(self.log_solved_charge[R, k])
        log_through, n = self.log_through(p, kvec), self.copies(R, k)
        log_m = math.log(n) + log_mu + log_through - log_solved_charge
        log_P = log_m + log_solved_charge - math.log(n) - log_through
        return Visit(self.grammar.rules[R], k, p, kvec, math.exp(log_mu), math.exp(log_m), math.exp(log_solved_charge),
                     math.exp(log_through), math.exp(log_P), log_m, log_solved_charge, log_through)

    def start_row(self, member: Member) -> tuple[np.ndarray, np.ndarray, float, np.ndarray]:
        """The fresh start's row: its classes `k`, the start law `q_k`, `Γ̄(s*)` and the door shares
        `m_k = n_* q_k (γ₀ + Γ̄(s, k)) / Γ̄(s*)` (on request; the draw reads `q` itself)."""
        s = self.grammar.start_index
        ks = member.classes.sizes
        q = member.class_law
        live = q > 0
        ks, q = ks[live], q[live]
        log_through = np.logaddexp(math.log(self.gamma0), self.log_solved_charge[s, ks])  # γ₀ + Γ̄(s, k), in logs
        log_start_solved_charge = float(np.logaddexp.reduce(np.log(q) + log_through))
        shares = np.exp(math.log(len(ks)) + np.log(q) + log_through - log_start_solved_charge)
        return ks, q, math.exp(log_start_solved_charge), shares

    def start_output(self, member: Member) -> tuple[np.ndarray, np.ndarray]:
        """The fresh start's classes `k` and the logs of the pricing output its door shares give,
        `P_k = m_k Γ̄(s*) / (n_* (γ₀ + Γ̄(s, k)))` with `m_k` the shares `start_row` reads off the start
        law (read off by the chart at the lifted charge): equal to `q_k` by the chart identity. On request
        (cached against the last `member`); the draw reads `q` itself (`start_law`)."""
        cached = getattr(self, "_start", None)
        if cached is not None and cached[0] is member:
            return cached[1], cached[2]
        s = self.grammar.start_index
        ks = member.classes.sizes
        q = member.class_law
        live = q > 0
        ks, q = ks[live], q[live]
        n = len(ks)
        log_through = np.logaddexp(math.log(self.gamma0), self.log_solved_charge[s, ks])  # γ₀ + Γ̄(s, k)
        log_start_solved_charge = float(np.logaddexp.reduce(np.log(q) + log_through))  # ln Γ̄(s*)
        log_m = math.log(n) + np.log(q) + log_through - log_start_solved_charge  # the door shares
        log_P = log_m + log_start_solved_charge - math.log(n) - log_through  # their pricing output
        self._start = (member, ks, log_P)
        return ks, log_P

    # -- the draw ------------------------------------------------------------------------------------

    def start_law(self, member: Member) -> tuple[np.ndarray, np.ndarray]:
        """The start law the root's class is drawn from: the classes `k` with `q_k > 0` and `ln q_k`
        (the member's class law; cached against the last `member`)."""
        cached = getattr(self, "_start_law", None)
        if cached is not None and cached[0] is member:
            return cached[1], cached[2]
        log_q = np.asarray(member.log_class_law, dtype=float)
        live = np.isfinite(log_q) & (member.class_law > 0)
        ks, log_q = member.classes.sizes[live], log_q[live]
        reached = (ks <= self.frontier) & np.isfinite(self.log_mass[self.grammar.start_index, np.minimum(ks, self.frontier)])
        if not len(ks) or not reached.all():
            raise Refused("the size law gives mass to " + ("no size class" if not len(ks) else
                          f"the size class {int(ks[~reached][0])}, which no derivation of the grammar has") +
                          ": it is the law of another pricing than the drawer's")
        self._start_law = (member, ks, log_q)
        return ks, log_q

    def draw(self, member: Member, rng: np.random.Generator, record: bool = False):
        """One derivation of the caller's grammar under the stage law `member`; with `record`, the
        `Visit`s of its nodes in preorder as well (the door share vector at each copy taken)."""
        ks, log_P0 = self.start_law(member)
        k0 = int(ks[_choose(log_P0, rng)])
        sequence: list[tuple[int, tuple[int, ...]]] = []
        visits: list[Visit] = []
        stack = [(self.grammar.start_index, k0)]
        while stack:
            R, k = stack.pop()
            p, kvec = self._node(R, k, rng)
            sequence.append((p, kvec))
            if record:
                visits.append(self.visit(R, k, p, kvec))
            stack.extend(reversed(list(zip(self.children[p], kvec))))
        derivation = _assemble(self.grammar, [p for p, _ in sequence])
        return (derivation, visits) if record else derivation

    def _node(self, R: int, k: int, rng: np.random.Generator) -> tuple[int, tuple[int, ...]]:
        """The copy drawn at `(R, k)`: the production by `P(p|R) C_p[k−1]`, then the children's classes,
        one child at a time given the classes before it — `μ`'s marginals, which are the pricing
        output's by the chart identity (no share is formed here; `visit` forms the drawn copy's)."""
        frontier = self.frontier
        prods = np.flatnonzero(self.grammar.prod_rule == R)
        idx = k - 1 if k < frontier else frontier - 1
        weights = self.log_P[prods] + np.array([self.total_law(p)[idx] for p in prods])
        p = int(prods[_choose(weights, rng)])
        if k < frontier:
            return p, self._exact_classes(p, k - 1, rng)
        return p, self._saturated_classes(p, rng)

    def _exact_classes(self, p: int, total: int, rng: np.random.Generator) -> tuple[int, ...]:
        """The children's classes when they carry exactly `total` nodes: child `i` at class `a` with
        weight `p_{S_i}(a)` times the law of the rest carrying `total − a`; the last child takes what
        is left (no draw)."""
        kids, kvec = self.children[p], []
        for i, S in enumerate(kids):
            rest = len(kids) - i - 1
            if rest == 0:
                a = total
            else:
                cands = np.arange(1, total - rest + 1)
                a = int(cands[_choose(self.log_mass[S, cands] + self.suffix[p][i + 1][total - cands], rng)])
            total -= a
            kvec.append(a)
        return tuple(kvec)

    def _saturated_classes(self, p: int, rng: np.random.Generator) -> tuple[int, ...]:
        """The children's classes when they carry at least `𝒥 − 1` nodes (the parent saturated): child
        `i` at any class `a`, weighted by the rest's tail beyond what is still needed (a saturated child
        frees the rest); the last child must cover what is still needed."""
        frontier, kids, kvec = self.frontier, self.children[p], []
        need = frontier - 1
        cands = np.arange(1, frontier + 1)
        for i, S in enumerate(kids):
            if i == len(kids) - 1:
                w = np.where(cands >= min(need, frontier), self.log_mass[S, cands], -np.inf)
            else:
                rest_tail = self.suffix_tail[p][i + 1][np.minimum(np.maximum(need - cands, 0), frontier - 1)]
                w = self.log_mass[S, cands] + np.where(cands < frontier, rest_tail, 0.0)
            a = int(cands[_choose(w, rng)])
            need = 0 if a >= frontier else max(need - a, 0)
            kvec.append(a)
        return tuple(kvec)


def _choose(log_w: np.ndarray, rng: np.random.Generator) -> int:
    """An index drawn with probability proportional to `e^{log_w}`."""
    top = np.max(log_w)
    if not np.isfinite(top):
        raise Refused("no production leads to this size class with a mass the doubles can tell from zero: build the size "
                      "tables further (SizeTables.extend) or draw at a smaller frontier")
    w = np.exp(log_w - top)
    c = np.cumsum(w)
    return int(min(np.searchsorted(c, rng.random() * c[-1], side="right"), len(w) - 1))


def _assemble(grammar: Any, sequence: list[int]) -> Derivation:
    """A derivation from its preorder sequence of production positions."""
    built: list[Derivation] = []
    for pos in reversed(sequence):
        p = grammar.productions[pos]
        kids = tuple(built.pop() for _ in p.refs)
        built.append(Derivation(p, kids))
    return built[0]
