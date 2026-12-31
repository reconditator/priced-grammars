"""Every structure change is a recorded change (VII.D23, VII.42, VII.42″; `structure/change.py`): the Lean names
the structure layer cites resolve, every concrete change names its Lean instance, and the round trip at
KEEP runs per change class on the small battery shapes (VII.42(c), VII.38)."""

import pathlib
import re

import lean_index
import pytest
from structure_oracle import assert_same, attempt, productions_with_refs, random_shares

import scfg
from grammars import BATTERY
from scfg import Grammar
from scfg.structure import (
    Add,
    Annotate,
    Block,
    Compose,
    Constrain,
    Cut,
    DepthLimit,
    Duplicate,
    Factor,
    Forget,
    Graft,
    GrammarProduct,
    Group,
    HeightAutomaton,
    Inline,
    Lift,
    Mask,
    Merge,
    Reinstate,
    ReinstateRestriction,
    Reroot,
    Restrict,
    Select,
    Split,
    Steps,
    StructureChange,
    Uninline,
    Union,
    Unmask,
    Unmerge,
    Word,
)
from scfg.structure.constrain import ReinstateConstraint

SMALL = [make for make in BATTERY if len(make().productions) < 12]
NAME = re.compile(r"PricedGrammars(?:\.[A-Za-z_][A-Za-z0-9_']*)+")


# -- the Lean cited ------------------------------------------------------------------------------------




@pytest.fixture(scope="module")
def lean_names():
    index = lean_index.tree_index_or_skip()
    names = {line.split("\t")[1] for line in index.read_text(encoding="utf-8").splitlines() if line.count("\t") >= 2}
    return names | lean_index.book_declarations(index.parent.parent / "Book")  # the statement layer's theorems too


def _changes() -> list[type]:
    out, todo = [], [StructureChange]
    while todo:
        for sub in todo.pop().__subclasses__():
            if sub.__module__.startswith("scfg.structure.") and sub not in out:
                out.append(sub)
                todo.append(sub)
    return out


def test_cited_lean_names_resolve(lean_names):
    """Every full Lean name cited anywhere in `scfg/structure/` names a shipped declaration."""
    root = pathlib.Path(scfg.__file__).resolve().parent / "structure"
    cited = set()
    for path in sorted(root.glob("*.py")):
        cited |= set(NAME.findall(path.read_text(encoding="utf-8")))
    assert len(cited) >= 40, sorted(cited)
    assert not (cited - lean_names), sorted(cited - lean_names)


def test_cited_lean_tokens_resolve(lean_names):
    """Every Lean-shaped backticked token of two or more dotted components in `scfg/structure/` (short
    forms included) resolves in the index: a full name, or the dotted suffix of exactly one entry
    (`lean_index.scan`)."""
    root = pathlib.Path(scfg.__file__).resolve().parent / "structure"
    missing, cited = lean_index.scan(sorted(root.glob("*.py")))
    assert cited >= 40, cited
    assert not missing, missing


def test_every_change_names_its_recorded_instance(lean_names):
    """Each of the 28 concrete changes (and the composite `Steps`) names, in its own class body, the
    Lean recorded change it is an instance of, or whose inverse it is (VII.42″: every named change is a
    recorded change)."""
    changes = _changes()
    assert len(changes) == 29, sorted(c.__name__ for c in changes)
    for cls in changes:
        assert "recorded" in vars(cls) and cls.recorded, cls.__name__
        assert not set(cls.recorded) - lean_names, (cls.__name__, cls.recorded)


# -- the round trip at KEEP, per change class (VII.42(c), VII.38) ----------------------------------------


G2 = 'T -> "c" T | "d"'


def _cases(g: Grammar, p) -> list:
    """`(origin, change)` pairs: changes of `p` (refused ones dropped), and the coarsest merge of each
    split grammar (a merge needs rules to merge); each change or its inverse is one of the 22 classes."""
    out = []
    second = Grammar.from_text(G2).price()

    def keep(origin, f):
        change = attempt(f)
        if change is not None:
            out.append((origin, change))

    for A in g.rules[1:]:
        keep(p, lambda: p.duplicate(A, lambda o: o.ref % 2))
        keep(p, lambda: p.duplicate(A, "parent"))
        keep(p, lambda: Annotate({A: 2}).apply(p))
        keep(p, lambda: scfg.compose(p, second, A))
    for q in g.productions:
        keep(p, lambda: p.mask([q.key]))
    for q in productions_with_refs(g)[:2]:
        keep(p, lambda: p.inline(q.key, 0))
        keep(p, lambda: p.factor(q.key, [0]))
    for R in g.rules:
        if len(g.rule(R)) >= 2:
            keep(p, lambda: p.group(R, [0, 1]))
    d = next((d for d in p.sample(50, seed=3) if d.children), None)
    if d is not None:
        keep(p, lambda: p.lift(Block.from_derivation(d, depth=1)))
    keep(p, lambda: scfg.union(p, second))
    keep(p, lambda: scfg.product(p, p))
    keep(p, lambda: p.constrain(HeightAutomaton(3)))
    for K in (2, 3):
        for mode in ("grow", "full"):
            keep(p, lambda: p.depth_limit(K, mode))
    for _, split in out:
        if type(split.change) is Split:
            keep(split.priced, lambda: split.priced.merge())
    for q in g.productions:
        keep(p, lambda: Restrict([q.key]).apply(p))
    keep(p, lambda: Add(g.start, list(g.productions[-1].body) if g.productions[-1].rule == g.start
                        else [scfg.Ref(g.productions[-1].rule)]).apply(p))
    keep(p, lambda: Graft({"fresh_r8": [["t"]]}).apply(p))
    for R in g.rules[1:2]:
        keep(p, lambda: Reroot(R).apply(p))
    keep(p, lambda: Word([Graft({"fresh_r8": [[scfg.Ref(g.start)], ["t"]]}), Reroot("fresh_r8")]).apply(p))
    return out


CLASSES = [Duplicate, Split, Annotate, Forget, Merge, Unmerge, Lift, Mask, Unmask, Inline, Uninline, Factor, Group,
           Union, Select, Compose, Cut, GrammarProduct, Constrain, ReinstateConstraint, DepthLimit, Reinstate,
           Restrict, ReinstateRestriction, Add, Graft, Reroot, Word]
OWN_INVERSE = (Forget, Unmerge, Uninline, Unmask, Merge, ReinstateRestriction, Word)  # inverses that have an inverse of their own


def test_the_battery_covers_every_change_class():
    assert sorted(c.__name__ for c in CLASSES) == sorted(c.__name__ for c in _changes() if c is not Steps)


@pytest.mark.parametrize("cls", CLASSES, ids=lambda c: c.__name__)
def test_round_trip_at_keep_per_change_class(cls):
    """For every change class: each change of the small battery shapes that is, or is undone by, a
    `cls` returns its original priced grammar at KEEP (skeleton, charge, shares, solved charges,
    pricing output). Where the undo is an inverse with an inverse of its own (forgetting, unmerging,
    uninlining, unmasking, the merge undoing a duplication), undoing the undo returns the changed
    grammar too, and counts for that class."""
    ran = 0
    for make in SMALL:
        g = make()
        p = g.price(shares=random_shares(g, 13))
        for origin, change in _cases(g, p):
            back = change.undo()
            if cls in (type(change.change), type(back.change)):
                assert_same(back.priced, origin)
                ran += 1
            if type(back.change) in OWN_INVERSE:
                again = back.undo()
                if cls in (type(back.change), type(again.change)):
                    assert_same(again.priced, change.priced)
                    ran += 1
    assert ran > 0, f"no battery case exercised {cls.__name__}"
