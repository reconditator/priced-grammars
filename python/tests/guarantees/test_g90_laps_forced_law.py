"""G90 -- the forced law of Laps.

Guarantee G90 (quoted):

    "The forced law of Laps: at every base, every ranges and switch, and every family, what the generator draws — each
    entry into a cyclic component taking a drawn minimum number of forced stays at its exit rules, the caller's rows
    everywhere, one child carrying the count on and the others drawing smaller ones — is the image under
    label-forgetting of the derivation law of a proper, strictly positive, subcritical law on a finite decorated
    skeleton (the pricing at the lifted charge, …), proper and of finite expected size on
    the derivations; below the forced prefix it is the caller's law exactly, down to the next entry into a cyclic
    component; every entry's chain has exactly its drawn number of forced stays and no path has more; at zero minimums
    and unit widths, with the reach switch off, it is the base."

Chapter 12: V.37 (a)-(e) (Lean: the theorems of V.37(a), `PricedGrammars.Book.ChapterV.rows_of_spent_eq_mul_entryFactor`, `PricedGrammars.Book.ChapterV.spine_forcedStays`, `PricedGrammars.Book.ChapterV.decoratedSkeleton_sum_rows_mul_eq`, `PricedGrammars.Book.ChapterV.forcedLaw_unforced`).

Oracles (independent of the package's recursions): `forced_oracle.outcomes`, the brute-force enumeration of every
decorated outcome of the generator read off the skeleton's tables (decorations summed per derivation, or kept apart); my
own walk of a drawn derivation with its labels (`ForcedLaw.draw(..., labels=...)`, the generator's own labels) for the
chain and the fall-back; `forced_oracle.decorated_powered_sum`, a Kleene iteration of the decorated system read off the
same tables; hand-computed rows; Monte Carlo on the generator's draws. Checks: (a) the decorated masses sum to one,
every decorated row is a probability vector of positive entries, the package's sum over decorations is the oracle's on
every enumerated derivation, the expected size is finite and is the draws' mean (5 standard errors); (b) at a spent node
and below it the caller's rows (chi-square on draws), each lower entry forced by its own range; (c) every entry's chain
has exactly its drawn count of forced stays and no path more; (d) a forced-stay row is the stay row (the caller's row
restricted to the stays); (e) the base setting draws and weighs as the base. Every family: the unit base, the Diversity
base and a caller's own probabilities. Not checked, and so not quoted, "at exactly one share vector": the door share vector, the one share vector whose
pricing output at the lifted charge is the decorated rows (I.21 on the decorated skeleton, V.37(a), `PricedGrammars.Book.ChapterV.chart_installedShares_eq_maskedRows_unique`) — a
theorem's object the package never forms, nor writes the decorated skeleton out; the Lean is the evidence.
"""

import math

import numpy as np
import pytest
from forced_oracle import decorated_powered_sum, derivations, outcomes
from scipy.stats import chisquare

import scfg
from scfg.bases import DiversityBase, UnitBase
from scfg.sweep.laps import ForcedLaw, Ranges
from scfg.sweep.laps.forced import ENTRY

SHAPES = {
    "one_exit_rule": ('S -> "a" S | "b"', {"S": [0.35, 0.65]}),
    "two_stays": ('S -> "a" S | "b" S | "c"', {"S": [0.2, 0.3, 0.5]}),
    "branching": ('S -> S S | "a"', {"S": [0.3, 0.7]}),
    "two_exit_rules": ('A -> "a" B | "x"\nB -> "b" A | A A | "y"', {"A": [0.4, 0.6], "B": [0.2, 0.2, 0.6]}),
    "exit_free": ('A -> "a" E | "x"\nE -> "e" A | "f" E A', {"A": [0.5, 0.5], "E": [0.7, 0.3]}),
    "switch": ('S -> "a" | T\nT -> "x" T | "y"', {"S": [0.6, 0.4], "T": [0.3, 0.7]}),
    "lower_component": ('S -> A\nA -> "a" A | B\nB -> D\nD -> "d" D | "e"',
                   {"S": [1.0], "A": [0.6, 0.4], "B": [1.0], "D": [0.3, 0.7]}),
}
SETTINGS = [((0,), (1,)), ((1,), (2,)), ((2,), (3,)), ((3,), (1,))]
FAMILIES = ["unit", "diversity", "own"]


def priced(shape, family):
    t, probs = SHAPES[shape]
    g = scfg.Grammar.from_text(t)
    if family == "own":
        return g.import_probabilities(probs)
    return (UnitBase if family == "unit" else DiversityBase)().build(g)


def law(q, L, W, switch=False):
    n = len(q.grammar.condensation)
    k = sum(1 for c in q.grammar.condensation if c.cyclic)
    L = tuple(L) * k if len(L) == 1 else tuple(L)
    W = tuple(W) * k if len(W) == 1 else tuple(W)
    assert n >= k
    return ForcedLaw(q, Ranges(L, W), switch)


@pytest.mark.parametrize("family", FAMILIES)
@pytest.mark.parametrize("shape", ["one_exit_rule", "two_stays", "two_exit_rules", "exit_free", "switch"])
@pytest.mark.parametrize("L,W", SETTINGS)
def test_a_proper_law_of_finite_expected_size_as_the_image_of_the_decorations(shape, family, L, W):
    """(a): the decorated masses sum to one (the Kleene iteration of the decorated system at order one, read off the
    skeleton's tables: the least solution's value at the start is the probability of a finite outcome), every
    enumerated decorated derivation has positive mass, and the forced law is the image: `log_mass` sums the oracle's
    decorations of each derivation; the expected size is finite, at least the enumerated partial sum, and the mean
    size of 3000 draws lies within five standard errors of it."""
    q = priced(shape, family)
    a = law(q, L, W, switch=(shape == "switch"))
    assert decorated_powered_sum(a, 1.0) == pytest.approx(1.0, abs=1e-9)
    dec = outcomes(a, max_size=10, decorated=True)
    assert dec and all(p > 0 for p in dec.values())
    summed = outcomes(a, max_size=10)
    assert sum(summed.values()) == pytest.approx(sum(dec.values()), rel=1e-12)
    for d, p in derivations(a, summed):
        assert a.log_mass(d) == pytest.approx(math.log(p), rel=1e-10, abs=1e-12)
    z = a.expected_size()
    assert math.isfinite(z) and sum(len(seq) * p for seq, p in summed.items()) <= z * (1 + 1e-9)
    rng = np.random.default_rng(23)
    sizes = np.array([a.draw(rng).size for _ in range(3000)], dtype=float)
    assert abs(sizes.mean() - z) <= 5 * sizes.std() / math.sqrt(len(sizes)) + 1e-9


@pytest.mark.parametrize("family", FAMILIES)
def test_the_decorated_rows_are_probability_vectors_in_the_callers_ratios(family):
    """(a), (d): every allowed production at a label is chosen in the caller's ratios within the allowed set — a
    forced-stay row is the stay row, the caller's row restricted to the stays (hand-computed), the labelled row the
    caller's on the component-reaching productions, a spent row the caller's whole row: every such row sums to one,
    entries positive."""
    for shape in ("two_stays", "two_exit_rules", "switch"):
        q = priced(shape, family)
        a = law(q, (2,), (2,), switch=(shape == "switch"))
        sk = a.sk
        P = np.asarray(q.probabilities.array, dtype=float)
        for R in range(sk.n_rules):
            ps = sk.rule_prods[R]
            if sk.is_exit_rule[R]:
                st = [p for p in ps if sk.stay[p]]
                row = np.exp(sk.logPf[st])
                np.testing.assert_allclose(row, P[st] / P[st].sum(), rtol=1e-12)
                assert row.sum() == pytest.approx(1.0) and np.all(row > 0)
            if sk.lr[ps].any() and sk.cyc[R] < 0:
                lr = [p for p in ps if sk.lr[p]]
                np.testing.assert_allclose(np.exp(sk.logPlr[lr]), P[lr] / P[lr].sum(), rtol=1e-12)
        # a spent or unforced row is the caller's whole row
        for R in range(sk.n_rules):
            prods, cum = sk.rows[R]
            np.testing.assert_allclose(np.diff(np.concatenate([[0.0], cum])), P[prods], rtol=1e-12, atol=1e-15)


def _labelled(a, rng):
    labels = []
    d = a.draw(rng, labels)
    return list(d.nodes()), labels, d


def _paths(a, d, labels):
    """For every entry node (its drawn count `m`): the most forced stays on a path from it inside its component and the
    forced stays along the continuation chain (followed by the counts: the child whose count is the parent's less one
    at a forced stay, the same at a pass)."""
    sk = a.sk
    nodes = list(d.nodes())
    index = {id(n): i for i, n in enumerate(nodes)}
    rule = sk.grammar.rule_positions
    out = []

    def comp(n):
        return sk.comp_of[rule[n.rule]]

    def forced_stays(n):
        R = rule[n.rule]
        return sk.cyc[R] >= 0 and sk.is_exit_rule[R] and labels[index[id(n)]] > 0

    def deepest(n):
        best = 0
        for c in n.children:
            if sk.cyc[rule[c.rule]] >= 0 and comp(c) == comp(n):
                best = max(best, deepest(c))
        return best + forced_stays(n)

    def chain(n):
        lab = labels[index[id(n)]]
        if lab == 0:
            return 0
        want = lab - 1 if forced_stays(n) else lab
        for c in n.children:
            if sk.cyc[rule[c.rule]] >= 0 and comp(c) == comp(n) and labels[index[id(c)]] == want:
                return forced_stays(n) + chain(c)
        return forced_stays(n)

    for i, n in enumerate(nodes):
        R = rule[n.rule]
        if sk.cyc[R] < 0:
            continue
        parent_same = any(id(c) == id(n) for p in nodes for c in p.children
                          if sk.cyc[rule[p.rule]] >= 0 and comp(p) == comp(n))
        if not parent_same:
            out.append((labels[i], deepest(n), chain(n)))
    return out


@pytest.mark.parametrize("shape", ["one_exit_rule", "two_stays", "branching", "two_exit_rules", "exit_free"])
def test_every_entry_chain_has_exactly_its_drawn_forced_stays_and_no_path_more(shape):
    """(c): "every entry with drawn minimum `m` has a path with exactly `m` forced stays (the continuations), and
    every path from the entry has at most `m` forced stays" — on the generator's own labels, 300 draws per shape."""
    q = priced(shape, "own")
    a = law(q, (2,), (3,))
    rng = np.random.default_rng(5)
    seen = 0
    for _ in range(300):
        _, labels, d = _labelled(a, rng)
        for m, most, sp in _paths(a, d, labels):
            assert 2 <= m <= 4 and most == m and sp == m
            seen += 1
    assert seen >= 300


def test_below_the_forced_prefix_the_callers_law_down_to_the_next_entry():
    """(b): "conditional on reaching a node with `ℓ = 0` and no label, the subtree is distributed exactly as `P`
    generates it from that nonterminal down to the next entry into a cyclic component, each such entry forced by its own
    range": spent `A` nodes choose by `A`'s row (chi-square), the lower cyclic component `D` is entered at its own
    minimum (at least 2 turns) and its spent nodes choose by `D`'s row; the oracle: below a spent `A` the enumerated
    subtree masses are the caller's products times the forced mass of the `D` entry."""
    q = priced("lower_component", "own")
    sk = ForcedLaw.base_law(q).sk
    iA, iD = sk.cyc[q.grammar.rule_index("A")], sk.cyc[q.grammar.rule_index("D")]
    L, W = [0, 0], [1, 1]
    L[iA], W[iA], L[iD], W[iD] = 1, 2, 2, 1
    a = ForcedLaw(q, Ranges(tuple(L), tuple(W)))
    rng = np.random.default_rng(3)
    counts = {"A": np.zeros(2), "D": np.zeros(2)}
    for _ in range(3000):
        nodes, labels, _ = _labelled(a, rng)
        d_turns = 0
        for n, lab in zip(nodes, labels):
            if n.rule in counts and lab == 0:
                counts[n.rule][n.production.index] += 1
            d_turns += n.rule == "D" and n.production.index == 0
        assert d_turns >= 2
    for r, row in (("A", [0.6, 0.4]), ("D", [0.3, 0.7])):
        assert chisquare(counts[r], np.array(row) * counts[r].sum()).pvalue > 1e-4
    A = q.grammar.rule_index("A")
    below = outcomes(a, rule=A, label=0, max_size=8)
    D_entry = outcomes(a, rule=q.grammar.rule_index("D"), label=ENTRY, max_size=8)
    pos = q.grammar.production_positions
    turn, leave, into = (pos[p.key] for p in q.grammar.productions if p.rule in ("A", "B"))
    assert len(below) > 3
    for seq, p in below.items():
        # the caller's A-turns, then A → B → D, then the forced D entry's own mass
        k = 0
        while seq[k] == turn:
            k += 1
        assert seq[k:k + 2] == (leave, into)
        expect = 0.6 ** k * 0.4 * 1.0 * D_entry[seq[k + 2:]]
        assert p == pytest.approx(expect, rel=1e-12)


@pytest.mark.parametrize("family", FAMILIES)
@pytest.mark.parametrize("shape", list(SHAPES))
def test_at_zero_minimums_and_unit_widths_it_is_the_base(shape, family):
    """(e): "at `L ≡ 0`, `W ≡ 1`, `sw = off` the forced law is `P`": the same draws from the same seed as the base's
    own sampler, and every enumerated derivation's mass is the caller's product of rows."""
    q = priced(shape, family)
    b = ForcedLaw.base_law(q)
    assert b.is_base
    rng = np.random.default_rng(17)
    assert [b.draw(rng) for _ in range(50)] == list(q.sample(50, seed=np.random.default_rng(17)))
    P = np.asarray(q.probabilities.array, dtype=float)
    for d, p in derivations(b, outcomes(b, max_size=9)):
        prod = math.prod(P[q.grammar.production_positions[n.production.key]] for n in d.nodes())
        assert p == pytest.approx(prod, rel=1e-12)
        assert b.log_mass(d) == pytest.approx(math.log(prod), rel=1e-12, abs=1e-12)
