"""REFINEMENT (VI.D18): a grammar `G♯` with a forgetting map onto `G`; fibres, copies, the uniform refinement.

A refinement of `G` (start `s`) is an admissible grammar `G♯` (start `s♯`) with a forgetting map `φ`: rules of
`G♯` onto rules of `G`, the fine start the only rule over `s`; for every fine rule `R′` its productions onto
those of `φ(R′)`; references matched in body order and respecting `φ`. The rules over `R` are its *copies*;
`k_{R′}(p)` is the number of productions of the copy `R′` over `p`. `Refinement` holds the two grammars and the
two maps and refuses, with the reason, anything that is not a refinement in that sense: a fine start that is
not over `s` or is not the only rule over it, a rule map or a production map that is not onto, a reference
whose fine rule is not over the coarse one.

Three ways to build one:

- `Refinement.of(change)`: a duplication (`Duplicate`, `Split`: copying a rule other than the start whole) or an
  annotation by values (`Annotate`, the start's value set a singleton), read off the change's own inverse
  (`Merge`, `Forget`), which returns `G` itself with the production correspondence the forgetting map is;
- `Refinement.by_rules(fine, coarse, rule_of)`: any pair of grammars with a rule map (names not given map to
  themselves), each fine production matched to the coarse production of its rule with the same body read
  through the map and the same cost and label. Forgetting only some of the values is this: an annotation by
  more values as `fine`, one by fewer as `coarse` (VI.D18, VI.35(f));
- the constructor, from the two grammars and the maps by position.

What it reads (each the shipped name it computes):

- `spread_rows(Q)`: the uniform refinement `Q(p|R)/k_{R′}(p)` of rows of `G`
  (`PricedGrammars.GrammarCoarsening.Coarsening.spreadRows`; proper, positive exactly where `Q` is, of
  `Q`'s spectral radius, its copies agreeing with forgotten row `Q`: `Refinement.spreadRows_theory`);
- `fibre_totals(f)`: `Σ_{p′ over p} f(p′)` over every copy
  (`PricedGrammars.GrammarCoarsening.Coarsening.prodFiberTotal`): a fine count vector forgotten;
- `copy_rows(rows)`: the forgotten row `f_{R′}(p) = Σ_{p′ over p at R′} P♯(p′|R′)` of every copy, as
  `(copy, coarse production, value)` entries (`PricedGrammars.GrammarCoarsening.Coarsening.fiberTotal`);
- `agreement(values, visited)`: FORGET's agreement test (`structure.duplicate.forgotten_rows`, the one test) on
  the copies `visited` marks: the forgotten rows where every two such copies agree, NaN over a row where they
  do not (`PricedGrammars.GrammarCoarsening.Coarsening.AgreesAt`,
  `PricedGrammars.GrammarCoarsening.Coarsening.forgetRows`);
- `forget(derivation)`: a derivation of `G♯` from `s♯` relabelled node by node into one of `G` from `s`, the same
  shape (`PricedGrammars.GrammarCoarsening.Refinement.forgetDerivation`); every derivation of `G` has a
  nonempty fibre (`PricedGrammars.GrammarCoarsening.Refinement.fiber`);
- `positions_in(grammar)`: where the productions of a grammar EM has masked (renumbered within each rule, rules
  pruned) sit in `G♯`.

Nothing here prices, installs or edits a law: rows go in and rows or counts come out; the share vectors are
`estimation.split_merge`'s.

## Implements
VI.D18 (refinement, forgetting, fibres, copies, copies that agree, the uniform refinement); the Lean structure
`PricedGrammars.GrammarCoarsening.Refinement` with its four fields checked (`vmap_surjective`,
`emap_surjective`, `vmap_start`, `eq_start_of_vmap_eq`), the reference bijection read as body order.

## Scope
The reference bijection is the body order: a refinement whose fine production lists its children in another
order than its coarse production is not built (`Duplicate`, `Split` and `Annotate` keep the order).
`by_rules` refuses a coarse rule with two productions of the same body, cost and label (the match would not be
a map). A fibre is never enumerated here: `estimation.split_merge` sums over it by dynamic programming.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any

import numpy as np
import scipy.sparse as sp

from .._frozen import set_frozen
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Ref
from ..maps import refuse_nan
from .change import Change, Skeleton
from .duplicate import Annotate, Duplicate, forgotten_rows


def _signature(p: Any, rename: Mapping[str, str] | None = None) -> tuple:
    """What a production matches by: its body (references renamed through `rename`), cost and label."""
    body = tuple(Ref(rename.get(s.name, s.name)) if (rename is not None and isinstance(s, Ref)) else s
                 for s in p.body)
    return body, p.cost, p.label


@dataclass(frozen=True, eq=False)
class Refinement:
    """A refinement `G♯ → G` (VI.D18): `fine` (`G♯`), `coarse` (`G`), `over[k]` the position in `coarse` of the
    production fine production `k` lies over, `copy_of[i]` the index in `coarse` of the rule fine rule `i` is a
    copy of. Checked on construction; refused (`Refused`, with the reason) when it is not a refinement."""

    fine: Grammar
    coarse: Grammar
    over: np.ndarray
    copy_of: np.ndarray
    multiplicity: np.ndarray = field(init=False, repr=False)
    skeleton: Skeleton = field(init=False, repr=False)

    def __post_init__(self) -> None:
        fine, coarse = self.fine, self.coarse
        if not isinstance(fine, Grammar) or not isinstance(coarse, Grammar):
            raise WrongType("a refinement joins two Grammar values (fine, coarse)")
        over, copy_of = np.array(self.over), np.array(self.copy_of)  # copies: the caller's arrays stay the caller's
        if over.dtype.kind not in "iu" or copy_of.dtype.kind not in "iu":
            raise WrongType("a refinement's maps are arrays of positions (ints)")
        over, copy_of = over.astype(np.int64), copy_of.astype(np.int64)
        if over.shape != (len(fine.productions),) or copy_of.shape != (len(fine.rules),):
            raise InvalidArgument("a refinement maps every fine production and every fine rule")
        if over.size and (over.min() < 0 or over.max() >= len(coarse.productions)):
            raise InvalidArgument("a fine production maps to a production of the coarse grammar")
        if copy_of.min() < 0 or copy_of.max() >= len(coarse.rules):
            raise InvalidArgument("a fine rule maps to a rule of the coarse grammar")
        s, s_fine = coarse.start_index, fine.start_index
        if copy_of[s_fine] != s:
            raise Refused(f"not a refinement (VI.D18): the fine start {fine.start!r} is not over the start "
                          f"{coarse.start!r}")
        starts = [fine.rules[i] for i in np.flatnonzero(copy_of == s)]
        if len(starts) != 1:
            raise Refused(f"not a refinement (VI.D18): the start {coarse.start!r} has the copies {starts}; the "
                          "fine start must be its only copy (an annotation gives the start a single value)")
        missing = sorted(set(coarse.rules) - {coarse.rules[i] for i in copy_of})
        if missing:
            raise Refused(f"not a refinement (VI.D18): the rule map is not onto; {missing} have no copy")
        for k, (p, o) in enumerate(zip(fine.productions, over)):
            q = coarse.productions[o]
            if copy_of[fine.rule_index(p.rule)] != coarse.rule_index(q.rule):
                raise Refused(f"not a refinement (VI.D18): {p.key} lies over {q.key}, a production of another "
                              f"rule than the one {p.rule!r} is a copy of")
            children = tuple(coarse.rules[copy_of[fine.rule_index(c)]] for c in p.refs)
            if children != q.refs:
                raise Refused(f"not a refinement (VI.D18): the references of {p.key} ({p.refs}) are not over "
                              f"those of {q.key} ({q.refs}) in body order")
        pairs = np.stack([fine.prod_rule, over])
        for i, R in enumerate(fine.rules):
            got = set(over[fine.prod_rule == i].tolist())
            want = set(np.flatnonzero(coarse.prod_rule == copy_of[i]).tolist())
            if got != want:
                lacking = [coarse.productions[o].key for o in sorted(want - got)]
                raise Refused(f"not a refinement (VI.D18): the production map of the copy {R!r} is not onto; "
                              f"nothing of it lies over {lacking}")
        _, inverse, counts = np.unique(pairs, axis=1, return_inverse=True, return_counts=True)
        set_frozen(self, over=over, copy_of=copy_of, multiplicity=counts[inverse.ravel()].astype(float))
        positions = [[] for _ in coarse.productions]
        for k, o in enumerate(over):
            positions[o].append(k)
        set_frozen(self, skeleton=Skeleton(coarse, None, tuple(tuple(x) for x in positions)))

    # -- construction ----------------------------------------------------------------------------------

    @classmethod
    def of(cls, change: Change) -> "Refinement":
        """The refinement a duplication or an annotation by values makes (VI.D18), read off the change's
        inverse: its skeleton on the new grammar returns the old grammar itself with, for every old
        production, the new productions over it (`Merge` for `Duplicate`/`Split`, `Forget` for `Annotate`)."""
        if not isinstance(change, Change):
            raise WrongType(f"Refinement.of reads a Change (from duplicate, split or annotate), not "
                            f"{type(change).__name__}")
        if not isinstance(change.change, (Duplicate, Annotate)):
            raise Refused(f"Refinement.of: {change.change.describe()} is not a refinement (VI.D18 names copying a "
                          "rule whole and giving every node a value); build other refinements with "
                          "Refinement.by_rules")
        fine = change.grammar
        back = change.inverse().skeleton(fine)
        over = np.empty(len(fine.productions), dtype=np.int64)
        for o, positions in enumerate(back.correspondence):
            over[list(positions)] = o
        coarse = back.grammar
        copy_of = np.empty(len(fine.rules), dtype=np.int64)
        for k, p in enumerate(fine.productions):
            copy_of[fine.rule_index(p.rule)] = coarse.prod_rule[over[k]]
        return cls(fine, coarse, over, copy_of)

    @classmethod
    def by_rules(cls, fine: Grammar, coarse: Grammar, rule_of: Mapping[str, str] | None = None) -> "Refinement":
        """The refinement whose rule map is `rule_of` (`{fine rule: coarse rule}`; a fine rule not named maps to
        the coarse rule of its own name): each fine production lies over the coarse production of its copy's
        rule whose body, read through the rule map, cost and label are its own. Refused when a fine rule has no
        image, a fine production no match, or a coarse rule two productions that match alike."""
        rule_of = dict(rule_of or {})
        unknown = sorted(set(rule_of) - set(fine.rules))
        if unknown:
            raise InvalidArgument(f"rule_of names {unknown}, which are not rules of the fine grammar")
        rename = {R: rule_of.get(R, R) for R in fine.rules}
        lost = sorted(R for R, C in rename.items() if C not in coarse.rule_positions)
        if lost:
            raise Refused(f"not a refinement (VI.D18): the fine rules {lost} map to no rule of the coarse grammar "
                          "(name their images in rule_of)")
        table: dict[tuple, int] = {}
        for k, q in enumerate(coarse.productions):
            key = (q.rule,) + _signature(q)
            if key in table:
                raise Refused(f"by_rules: {coarse.productions[table[key]].key} and {q.key} have the same body, cost "
                              "and label, so a match by body is not a map; build the refinement from its maps")
            table[key] = k
        over = np.empty(len(fine.productions), dtype=np.int64)
        for k, p in enumerate(fine.productions):
            o = table.get((rename[p.rule],) + _signature(p, rename))
            if o is None:
                raise Refused(f"not a refinement (VI.D18): {p.key} ({p.text}) lies over no production of "
                              f"{rename[p.rule]!r}")
            over[k] = o
        copy_of = np.array([coarse.rule_index(rename[R]) for R in fine.rules], dtype=np.int64)
        return cls(fine, coarse, over, copy_of)

    # -- readings --------------------------------------------------------------------------------------

    def copies(self, rule: str) -> tuple[str, ...]:
        """The copies of the coarse rule `rule`, in the fine grammar's order."""
        r = self.coarse.rule_index(rule)
        return tuple(self.fine.rules[i] for i in np.flatnonzero(self.copy_of == r))

    def spread_rows(self, Q: Any) -> np.ndarray:
        """The uniform refinement of rows `Q` of the coarse grammar: `Q(p|R)/k_{R′}(p)` on every fine production
        (VI.D18).

        Lean: `PricedGrammars.GrammarCoarsening.Coarsening.spreadRows`."""
        refuse_nan(Q, "spread_rows", [p.key for p in self.coarse.productions])
        Q = np.asarray(Q, dtype=float)
        if Q.shape != (len(self.coarse.productions),):
            raise InvalidArgument("spread_rows reads one value per production of the coarse grammar")
        return Q[self.over] / self.multiplicity

    def fibre_totals(self, values: Any) -> np.ndarray:
        """`Σ_{p′ over p} values(p′)` over every copy, per coarse production; `values` has one number per fine
        production.

        Lean: `PricedGrammars.GrammarCoarsening.Coarsening.prodFiberTotal`."""
        refuse_nan(values, "fibre_totals", [p.key for p in self.fine.productions])
        values = np.asarray(values, dtype=float)
        if values.shape != (len(self.fine.productions),):
            raise InvalidArgument("fibre_totals reads one value per production of the fine grammar")
        return np.bincount(self.over, values, minlength=len(self.coarse.productions))

    def copy_rows(self, rows: Any) -> sp.coo_matrix:
        """The forgotten rows `f_{R′}(p) = Σ_{p′ over p at R′} rows(p′)` of every copy: a sparse matrix, fine rule
        by coarse production, an entry wherever `p` is a production of `φ(R′)`."""
        refuse_nan(rows, "copy_rows", [p.key for p in self.fine.productions])
        rows = np.asarray(rows, dtype=float)
        if rows.shape != (len(self.fine.productions),):
            raise InvalidArgument("copy_rows reads one value per production of the fine grammar")
        F = sp.csr_matrix((rows, (self.fine.prod_rule, self.over)),
                          shape=(len(self.fine.rules), len(self.coarse.productions)))
        F.sum_duplicates()
        return F.tocoo()

    def agreement(self, values: Any, visited: Any = None) -> np.ndarray:
        """FORGET's agreement test on the copies `visited` marks (a boolean per fine rule; every copy when None):
        per coarse production the total of `values` over its fine productions within one copy where every two
        marked copies of its rule agree, NaN over a row where they do not. A rule with no marked copy is read at
        its first copy (no two copies to compare)."""
        fine, sk = self.fine, self.skeleton
        refuse_nan(values, "agreement", [p.key for p in fine.productions])
        values = np.asarray(values, dtype=float)
        if values.shape != (len(fine.productions),):
            raise InvalidArgument("agreement reads one value per production of the fine grammar")
        visited = np.ones(len(fine.rules), dtype=bool) if visited is None else np.asarray(visited, dtype=bool)
        keep = visited[fine.prod_rule]
        corr = []
        for positions in sk.correspondence:
            marked = tuple(k for k in positions if keep[k])
            if not marked:
                first = fine.prod_rule[positions[0]]
                marked = tuple(k for k in positions if fine.prod_rule[k] == first)
            corr.append(marked)
        return forgotten_rows(values, fine, Skeleton(sk.grammar, None, tuple(corr)))

    def forget(self, derivation: Derivation) -> Derivation:
        """The derivation of the coarse grammar a fine derivation forgets to: the same shape, each node relabelled
        by the production it lies over.

        Lean: `PricedGrammars.GrammarCoarsening.Refinement.forgetDerivation`."""
        fine, coarse = self.fine, self.coarse
        if derivation.rule != fine.start:
            raise InvalidArgument(f"forget reads a derivation from the fine start {fine.start!r}, not from "
                                  f"{derivation.rule!r}")
        built: dict[int, Derivation] = {}
        order = list(derivation.nodes())
        for node in reversed(order):  # children before parents; iterative (deep derivations)
            k = fine.production_positions.get(node.production.key)
            if k is None or fine.productions[k] != node.production:
                raise InvalidArgument(f"{node.production!r} is not a production of the fine grammar")
            built[id(node)] = Derivation(coarse.productions[self.over[k]],
                                         tuple(built[id(c)] for c in node.children))
        return built[id(derivation)]

    def positions_in(self, grammar: Grammar) -> np.ndarray:
        """For each production of `grammar` — the fine grammar or one EM's masks left (rules pruned, the kept
        productions renumbered in order) — its position in the fine grammar, matched in order by body, cost and
        label. Productions alike in all three are matched in order too: EM masks them together (they carry the
        same expected uses up to their probabilities, so all or none count zero). Refused when `grammar` is not
        one."""
        fine = self.fine
        if grammar is fine or grammar.productions == fine.productions:
            return np.arange(len(fine.productions))
        out = np.empty(len(grammar.productions), dtype=np.int64)
        for R in grammar.rules:
            if R not in fine.rule_positions:
                raise InvalidArgument(f"the grammar handed has the rule {R!r}, which the fine grammar does not")
            candidates = list(np.flatnonzero(fine.prod_rule == fine.rule_index(R)))
            j = 0
            for q in grammar.rule(R):
                while j < len(candidates) and _signature(fine.productions[candidates[j]]) != _signature(q):
                    j += 1
                if j == len(candidates):
                    raise InvalidArgument(f"{q.key} ({q.text}) is not a production of the fine grammar kept in "
                                          "order: the grammar handed is not the fine grammar with productions masked")
                out[grammar.production_positions[q.key]] = candidates[j]
                j += 1
        return out

    def __repr__(self) -> str:
        return (f"<Refinement {len(self.fine.rules)} rules over {len(self.coarse.rules)}, "
                f"{len(self.fine.productions)} productions over {len(self.coarse.productions)}>")
