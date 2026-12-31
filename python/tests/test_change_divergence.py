"""`Change.divergence`, II.28's divergence between the law of `G′` and the law of `G` read through the
change's derivation map (VII.28(d); Lean PricedGrammars.Book.ChapterVII.duplicate_pricing_divergence, PricedGrammars.Book.ChapterVII.bisimulation_pricing_divergence, PricedGrammars.Book.ChapterVII.replicate_law_divergence, the
union cell PricedGrammars.Book.ChapterVII.unionGraph_summand_divergence and the book's readings of the other changes); the composition
cell on its contexts (PricedGrammars.Book.ChapterVII.composeGraph_contextLaw_treeDivergence, `union.context_divergence`). The oracle reads the map itself: `Σ_{τ′} P′(τ′) ln(P′(τ′)/P_G(back(τ′)))` over
enumerated derivations of `G′` (`Change.back`, the tree map), for every change whose map is a bijection or an
injection into `Der(G)`."""

import math

import numpy as np
import pytest

import scfg
from scfg import measure
from scfg.errors import InvalidArgument, OutOfRange, Refused, WrongType
from scfg.structure import Equal, Law
from scfg.structure.automaton import HeightAutomaton, SizeWindow
from scfg.structure.union import context_divergence, context_law, summand_divergence

G = scfg.Grammar.from_text('S -> S A | "x" | B\nA -> "a" | "b" A\nB -> "c" | "d"')
SHARES = {"S": [0.2, 2.2, 0.6], "A": [1.6, 0.4], "B": [0.5, 1.5]}


def priced():
    return G.price(shares=SHARES)


def oracle(change, limit=6000):
    """`Σ_{τ′} P′(τ′) ln(P′(τ′)/P_G(back τ′))` over the derivations of `G′` in decreasing probability, until the mass
    read is within 1e-9 of one (or every derivation of a finite set is read, or `limit` are): `(value, tail mass)`."""
    new, old = change.priced, change.source
    total = mass = 0.0
    first = 0
    while mass < 1 - 1e-9 and first < limit:
        try:
            chunk = scfg.enumerate(new, first=first, count=200, order="probability")
        except OutOfRange:
            chunk = ()
            while True:  # the last positions of a finite set, one at a time
                try:
                    chunk += scfg.enumerate(new, first=first + len(chunk), count=1, order="probability")
                except OutOfRange:
                    break
            first = limit
        for d in chunk:
            w = measure.derivation_probability(new, d)
            mass += w
            total += w * (-measure.surprisal(new, d) + measure.surprisal(old, change.back(d)))
        first += len(chunk) if first < limit else 0
    assert mass > 1 - 1e-5
    return total, 1 - mass


def close_to_oracle(value, change):
    """`value` within the oracle's truncation: 50 nats per unit of unread mass (the log-ratios here stay below that)."""
    expected, tail = oracle(change)
    return abs(value - expected) <= 50 * tail + 1e-9 * max(1.0, abs(expected))


def test_duplication_at_the_refined_shares_moves_nothing():
    """VII.28(d), duplication: under a data charge at the shares KEEP hands on, both orders are zero; at equal
    shares the law moves and the forward value is the oracle's."""
    p = priced()
    keep = p.duplicate("A")
    assert keep.divergence() == pytest.approx(0.0, abs=1e-12)
    assert keep.divergence("back") == pytest.approx(0.0, abs=1e-12)
    equal = p.duplicate("A", shares=Equal())
    assert equal.divergence() > 1e-3 and equal.divergence("back") > 1e-3
    assert close_to_oracle(equal.divergence(), equal)
    assert keep.divergence(policy=Equal()) == pytest.approx(equal.divergence(), rel=1e-12)


def test_merge_of_a_split_at_equal_shares_moves_nothing():
    """VII.28(d), merge: a bisimulation merge at share-consistent shares (equal shares are), both orders zero."""
    split = G.price().duplicate("A", shares=Equal())
    merged = split.priced.merge()
    assert merged.divergence() == pytest.approx(0.0, abs=1e-12)
    assert merged.divergence("back") == pytest.approx(0.0, abs=1e-12)


@pytest.mark.parametrize("make", [
    lambda p: p.factor(("S", 0), [0]),
    lambda p: p.factor(("S", 0), [0], shares=Equal()),
    lambda p: p.group("S", [0, 2]),
    lambda p: p.group("S", [0, 2], shares=Equal()),
    lambda p: p.inline(("S", 2), 0),
    lambda p: p.inline(("S", 2), 0, shares=Equal()),
])
def test_bijections_against_the_tree_map(make):
    """FACTOR, GROUP, INLINE (bijections, VII.27(a), VII.32(a), VII.33(a)): the forward value is the oracle's,
    both orders are `≥ 0`, and at LAW both are zero."""
    change = make(priced())
    assert close_to_oracle(change.divergence(), change)
    assert change.divergence("back") >= -1e-12
    assert change.divergence(policy=Law()) == pytest.approx(0.0, abs=1e-12)


def test_mask_is_read_on_G_through_the_inclusion():
    """A mask: the measure's mask case (II.D14) on `G`; the other order is `+∞` (`G` draws masked derivations)."""
    p = priced()
    m = p.mask(("A", 1))
    assert m.divergence() == pytest.approx(measure.divergence(m.priced, p), rel=1e-12)
    assert close_to_oracle(m.divergence(), m)
    assert m.divergence("back") == math.inf


@pytest.mark.parametrize("automaton", [SizeWindow(1, 6), SizeWindow(2, 9), HeightAutomaton(3)])
def test_constrain_at_law_is_minus_log_acceptance(automaton):
    """CONSTRAIN through VII.25(b)'s bijection onto the accepted derivations, read on `G`: at LAW (the conditional
    law) the forward value is `−ln P(A)`; at KEEP it is the oracle's; the other order is `+∞`."""
    p = priced()
    law = p.constrain(automaton, shares=Law())
    assert law.divergence() == pytest.approx(-math.log(p.acceptance_probability(automaton)), rel=1e-10)
    assert law.divergence("back") == math.inf
    keep = p.constrain(automaton)
    assert close_to_oracle(keep.divergence(), keep)


@pytest.mark.parametrize("K", [2, 3, 4])
def test_depth_limit_at_law_is_minus_log_of_the_height_mass(K):
    """DEPTH-LIMIT through VII.26(a)'s bijection onto the derivations of height at most `K`: `−ln P(height ≤ K)` at LAW."""
    p = priced()
    change = p.depth_limit(K, shares=Law())
    assert change.divergence() == pytest.approx(-math.log(p.acceptance_probability(HeightAutomaton(K))), rel=1e-10)
    keep = p.depth_limit(K)
    assert close_to_oracle(keep.divergence(), keep)


def test_annotation_is_read_on_the_annotated_skeleton():
    """An annotation (VII.3(b)–(d)): the equal-share law against the law at the one share vector that reproduces
    `G`'s; zero at LAW, positive at EQUAL here."""
    p = priced()
    law = p.annotate({"A": 2}, shares=Law())
    assert law.divergence() == pytest.approx(0.0, abs=1e-12)
    equal = p.annotate({"A": 2}, shares=Equal())
    assert equal.divergence() > 1e-4
    assert equal.divergence() == pytest.approx(measure.divergence(equal.priced, law.priced), rel=1e-12)


def test_refusals():
    p = priced()
    with pytest.raises(InvalidArgument):
        p.duplicate("A").divergence("sideways")
    with pytest.raises(Refused):
        scfg.compose(p, p, "A").divergence()
    with pytest.raises(WrongType):
        summand_divergence(p.duplicate("A"))
    with pytest.raises(WrongType):
        context_divergence(scfg.union(p, p))
    with pytest.raises(InvalidArgument):
        context_law(p, "S", 1.0)


# -- the union cell of VII.28(d) (PricedGrammars.Book.ChapterVII.unionGraph_summand_divergence) ----------------------------------


@pytest.mark.parametrize("mixture", [None, (0.2, 0.3, 0.5)])
def test_union_summand_sits_at_minus_log_nu(mixture):
    """VII.28(d), the union: "a summand's law sits at divergence −ln ν_i from the whole". The oracle is II.D14's
    mask law (the start row cut to the one summand, every other row the union's) read by `measure.divergence`."""
    p = priced()
    q = G.price(shares={"S": [1.0, 1.0, 1.0], "A": [0.3, 1.7], "B": [1.2, 0.8]})
    r = scfg.Grammar.from_text('S -> "u" S | "v"').price()
    change = scfg.union(p, q, r, mixture=mixture)
    whole = change.priced
    fresh = whole.grammar.start
    nu = whole.probabilities.row(fresh)
    for i in range(3):
        alone = whole.mask([(fresh, j) for j in range(3) if j != i]).priced
        assert summand_divergence(change, i) == pytest.approx(-math.log(nu[i]), rel=1e-12)
        assert summand_divergence(change, i) == pytest.approx(measure.divergence(alone, whole), rel=1e-9)
    # Change.divergence: G's law first is −ln ν_1 at KEEP; the whole first is infinite
    assert change.divergence("back") == pytest.approx(-math.log(nu[0]), rel=1e-12)
    assert change.divergence("forward") == math.inf
    with pytest.raises(InvalidArgument):
        summand_divergence(change, 3)


def test_union_back_adds_the_moved_rows_off_keep():
    """Off KEEP (equal shares on the union) the summand's rows move: `back` is `−ln ν_1` plus the divergence of
    `G`'s rows from the union's on `G`'s rules (the chain rule at the root)."""
    p = priced()
    change = scfg.union(p, p, shares=Equal())
    nu = change.priced.probabilities.row(change.priced.grammar.start)
    moved = G.price(shares=None)
    assert change.divergence("back") == pytest.approx(-math.log(nu[0]) + measure.divergence(p, moved), rel=1e-9)
    assert change.divergence("back") > -math.log(nu[0]) + 1e-4


# -- the composition cell of VII.28(d) (PricedGrammars.Book.ChapterVII.composeGraph_contextLaw_treeDivergence) ---------------------

G1 = scfg.Grammar.from_text('s -> A X | "b"\nA -> "a" X | "a"\nX -> "c" | "d" X | B\nB -> "e"')
G1_SHARES = {"s": [1.3, 0.7], "A": [0.4, 1.6], "X": [1.0, 0.5, 1.5], "B": [1.0]}


def _context_oracle(g1, layer_rows, X):
    """`Σ_R v(R) KL_R` on `G_1`'s rules other than `X` (every reference to `X` a leaf), from `G_1`'s start, the
    visits `v` under the first law: my own linear solve on the rows handed in, `{R: (first row, second row)}`."""
    rules = [R for R in g1.rules if R != X and R in layer_rows]
    idx = {R: k for k, R in enumerate(rules)}
    M = np.zeros((len(rules), len(rules)))
    for R in rules:
        for prob, p in zip(layer_rows[R][0], g1.rule(R)):
            for S in p.refs:
                if S != X:
                    M[idx[R], idx[S]] += prob
    e = np.zeros(len(rules))
    e[idx[g1.start]] = 1.0
    v = np.linalg.solve(np.eye(len(rules)) - M.T, e)
    kl = [float(np.sum(a * np.log(a / b))) for a, b in (layer_rows[R] for R in rules)]
    return float(v @ np.array(kl))


@pytest.mark.parametrize("charge", [None, scfg.UnitCharge()])
@pytest.mark.parametrize("text", ['t -> "c" "c" | "d" t | "e"', 't -> "c" | "d" t t'])
def test_composition_context_laws_and_their_divergence(charge, text):
    """VII.28(d), the composition, clauses (a)–(d): the context law of `G_1` at `Γ̄_1(X)` is `G_1`'s own rows on its
    rules other than `X` (b); the composition's at `Γ̄_2(s_2)` is the composition's rows on the rules of `G_1` it keeps
    (c); both are proper and strictly positive (a); the divergence from `s_1` is finite and equals my visit-weighted
    row divergence on those rows (d). The orphan `B` (reached only through `X`) is pruned."""
    p1 = G1.price(charge=charge, shares=G1_SHARES)
    p2 = scfg.Grammar.from_text(text).price(charge=charge)
    change = scfg.compose(p1, p2, "X")
    cd = context_divergence(change)
    assert cd.base_held_value == pytest.approx(p1.solved_charge["X"], rel=1e-12)
    assert cd.composed_held_value == pytest.approx(p2.solved_charge["t"], rel=1e-12)
    assert set(cd.base.grammar.rules) == set(cd.composed.grammar.rules) == {"s", "A"}
    rows = {}
    for R in ("s", "A"):
        base_row, comp_row = cd.base.probabilities.row(R), cd.composed.probabilities.row(R)
        np.testing.assert_allclose(base_row, p1.probabilities.row(R), rtol=1e-10)            # (b)
        np.testing.assert_allclose(comp_row, change.priced.probabilities.row(R), rtol=1e-10)  # (c)
        assert np.all(base_row > 0) and np.all(comp_row > 0)                                  # (a)
        np.testing.assert_allclose(base_row.sum(), 1.0, rtol=1e-12)
        rows[R] = (comp_row, base_row)
    assert 0 < cd.value < math.inf                                                            # (d)
    assert cd.value == pytest.approx(_context_oracle(G1, rows, "X"), rel=1e-9)


def test_composition_divergence_is_zero_at_equal_prices():
    """VII.28(d), the composition, clause (e): zero when the charges agree and `Γ̄_2(s_2) = Γ̄_1(X)` — here `G_2` is
    `X`'s own sub-grammar at `X`'s shares, renamed."""
    p1 = G1.price(shares=G1_SHARES)
    p2 = scfg.Grammar.from_text('t -> "c" | "d" t | B\nB -> "e"').price(shares={"t": [1.0, 0.5, 1.5], "B": [1.0]})
    cd = context_divergence(scfg.compose(p1, p2, "X"))
    assert cd.composed_held_value == pytest.approx(cd.base_held_value, rel=1e-12)
    assert cd.value == pytest.approx(0.0, abs=1e-12)
