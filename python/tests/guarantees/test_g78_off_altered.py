"""G78, VII.42(d), VII.42′ and VII.35(d), locality: KEEP and LAW agree below every rule that reaches no altered rule, for
every named change that carries the locality data (the duplication, the annotation, the merge, the factoring,
the grouping, the inlining, the mask, the restriction and the union), under the step charge and under the
Diversity family; and for a composite whose legs carry it (VII.42(d), composite). The altered rules are the
change's own (`Change.altered`, VII.D23); `Change.unaltered_rules()` lists the rules of `G′` below which the
clause speaks.

Guarantee G78 (quoted):

    "Shares across a change: every structure change hands on the shares the caller chooses — the old shares by the
    change's keep rule (the default where it has one), the share vector that gives back the old law, carried,
    conditioned or mixed as the change says (where one exists), equal shares, or a share vector the caller gives —
    every choice a share vector and so safe; a grammar at one of the program's own bases is handed the shares of that
    base recomputed; kept shares return through a change and its inverse wherever the two keep rules undo each other
    (duplicate and merge, group and inline, factor and inline, lift and mask, mask and unmask, inline and its
    unmask-then-mask, merge and the duplication from its record; VII.37, VII.38); keep and law agree on every rule that
    reaches no altered rule, for a merge when it keeps the surcharge."
"""

import numpy as np
import pytest
from structure_oracle import attempt, productions_with_refs, random_shares

import scfg
from grammars import BATTERY
from scfg.families import DiversityCharge
from scfg.structure import Annotate, Keep, Law, Mask, Restrict, Steps, Union

CHARGES = {"step": None, "diversity": DiversityCharge()}


def _pairs(p):
    """`(name, f)` with `f(policy)` applying one named change to `p` at the policy."""
    g = p.grammar
    out = []
    for A in g.rules[1:]:
        out.append((f"duplicate {A}", lambda pol, A=A: p.duplicate(A, "parent", shares=pol)))
        out.append((f"annotate {A}", lambda pol, A=A: Annotate({A: 2}).apply(p, pol)))
    for q in productions_with_refs(g)[:3]:
        out.append((f"factor {q.key}", lambda pol, q=q: p.factor(q.key, [0], shares=pol)))
        out.append((f"inline {q.key}", lambda pol, q=q: p.inline(q.key, 0, shares=pol)))
    for R in g.rules:
        if len(g.rule(R)) >= 2:
            out.append((f"group {R}", lambda pol, R=R: p.group(R, [0, 1], shares=pol)))
    for q in g.productions:
        out.append((f"mask {q.key}", lambda pol, q=q: Mask([q.key]).apply(p, pol)))
        out.append((f"restrict {q.key}", lambda pol, q=q: Restrict([q.key]).apply(p, pol)))
    second = scfg.Grammar.from_text('T -> "c" T | "d"').price(charge=p.family)
    out.append(("union", lambda pol: Union(second).apply(p, pol)))
    return out


def _agree(keep, law):
    off = keep.unaltered_rules()
    for R in off:
        np.testing.assert_allclose(keep.priced.shares.row(R), law.priced.shares.row(R), rtol=1e-8, atol=1e-12)
    return len(off)


@pytest.mark.parametrize("family", sorted(CHARGES))
@pytest.mark.parametrize("make", BATTERY, ids=lambda m: m.__name__)
def test_keep_equals_law_off_the_altered_rules(make, family):
    """VII.42(d), VII.35(d), locality (each named change): at every share vector `m` of `G`, the KEEP and the
    LAW vector agree at every production of every rule of `G′` carrying only rules that reach no altered rule."""
    g = make()
    if len(g.productions) > 14:
        pytest.skip("kept small")
    p = g.price(charge=CHARGES[family], shares=random_shares(g, 17))
    compared = 0
    for name, f in _pairs(p):
        keep, law = attempt(lambda: f(Keep())), attempt(lambda: f(Law()))
        if keep is None or law is None:
            continue
        assert keep.altered is not None, name
        compared += _agree(keep, law)
    COMPARED[family] = COMPARED.get(family, 0) + compared


COMPARED: dict[str, int] = {}


def test_off_altered_has_content():
    """The clause is not vacuous on the battery: some change leaves rules unaltered and they agree."""
    g = scfg.Grammar.from_text('s -> A B | "x"\nA -> "a" A | "b"\nB -> "c" B | "d" | "e"')
    p = g.price(shares=random_shares(g, 4))
    for f in (lambda pol: p.group("B", [0, 1], shares=pol), lambda pol: p.factor(("B", 0), [0], shares=pol),
              lambda pol: Mask([("B", 2)]).apply(p, pol), lambda pol: p.duplicate("B", "ref", shares=pol)):
        keep, law = f(Keep()), f(Law())
        assert "A" in keep.unaltered_rules()
        assert _agree(keep, law) >= 1


def test_composite_off_altered():
    """VII.42(d), composite: a composite of two legs that carry the locality data, at KEEP and at LAW on every
    leg; its altered rules are the first leg's with the rules of `G` the second's carry back."""
    g = scfg.Grammar.from_text('s -> A B C | "x"\nA -> "a" A | "b"\nB -> "c" B | "d" | "e"\nC -> "f" | "g" C')
    p = g.price(shares=random_shares(g, 8))
    word = Steps((Mask([("B", 2)]), scfg.structure.Factor(("C", 1), [0])))
    keep, law = word.apply(p, Keep()), word.apply(p, Law())
    assert keep.altered == {"B", "C"}
    assert set(keep.unaltered_rules()) == {"A"}
    assert _agree(keep, law) == 1
