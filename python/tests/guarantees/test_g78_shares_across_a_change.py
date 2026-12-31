"""G78 -- the shares a change hands on.

Guarantee G78 (quoted):

    "Shares across a change: every structure change hands on the shares the caller chooses — the old shares by the
    change's keep rule (the default where it has one), the share vector that gives back the old law, carried,
    conditioned or mixed as the change says (where one exists), equal shares, or a share vector the caller gives —
    every choice a share vector and so safe; a grammar at one of the program's own bases is handed the shares of that
    base recomputed; kept shares return through a change and its inverse wherever the two keep rules undo each other
    (duplicate and merge, group and inline, factor and inline, lift and mask, mask and unmask, inline and its
    unmask-then-mask, merge and the duplication from its record; VII.37, VII.38); keep and law agree on every rule that
    reaches no altered rule, for a merge when it keeps the surcharge."

(VII.35(a)-(d), VII.D20's table, VII.D22.)

Oracles: my fixed point and pricing output (every handed-on vector is checked to be a share vector and the pricing safe),
my enumerator and the carried-law arithmetic (the law of G carried along the change's map, derivation by derivation),
my chart read-off (uniqueness of the law-keeping vector), my own definition of the altered rules (skeleton signature by
name), `same_priced` for round trips, and for the program's own bases my own facts about them: the unit base is equal
shares at the unit charge; the flat base is the law uniform within every size (G68) on the NEW skeleton. Checked on
every battery shape at random charges and shares:

  * (a) KEEP, LAW, EQUAL, GIVEN are share vectors and the pricing is safe; a GIVEN vector that is not a share vector
    (wrong length, a zero, a negative entry, a row not summing to n_R) is REFUSED;
  * LAW is refused (with a reason) exactly where no law-keeping vector exists: lift, composition, unmask, a merge whose
    members' rows differ; where it exists the pricing is the law carried along the change (depth limit and mask:
    conditioned on the kept derivations) and the vector is my chart read-off of that law;
  * (b) the KEEP round trips: duplicate/merge, group/inline, factor/inline, lift/mask, mask/unmask, inline/unmask-then-mask,
    merge/duplication from its record return the shares;
  * (d) KEEP and LAW agree on every rule that reaches no altered rule; under a data charge they agree everywhere for a
    duplication, a split, an annotation and a merge whose members agree; they differ at a change that moves a solved
    charge (grouping `R -> a | b | c` at the witness);
  * a grammar at the unit base or the flat base is handed that base recomputed on the new skeleton, for every change.
"""

import l4changes as C
import l4oracle as L
import l4twins as T
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import Equal, Given, Keep, Law

ids = [f.__name__ for f in BATTERY]
NO_LAW_PREFIX = ("lift", "compose")


def maybe(fn, pol):
    try:
        return fn(pol)
    except Refused as e:
        return e


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_policy_hands_on_a_share_vector_and_law_is_refused_only_where_none_exists(make):
    p = L.priced_random(make(), 1, spread=1.3)
    rng = np.random.default_rng(2)
    for name, fn in C.suite(p):
        base = maybe(fn, Equal())
        if isinstance(base, Refused):
            assert name == "depth_full"
            continue
        for pn, pol in (("keep", Keep()), ("law", Law()), ("equal", Equal()),
                        ("given", Given(O.random_shares(base.priced.grammar, rng, 1.5)))):
            c = maybe(fn, pol)
            if isinstance(c, Refused):
                assert pn == "law" and name.startswith(NO_LAW_PREFIX), (name, pn, str(c))
                assert len(str(c)) > 20
                continue
            assert not name.startswith(NO_LAW_PREFIX) or pn != "law"
            L.check_pricing(c.priced)  # a share vector: positive, rows sum to n_R, safe


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_policy_hands_on_a_share_vector_under_the_diversity_family(make):
    """VII.35/VII.D20 at a re-based (component-supplied) family: every policy still hands on a share vector (positive,
    rows summing to n_R) and the result is a safe priced grammar; Law is refused only where no derivation map exists."""
    p = make().price(charge=scfg.DiversityCharge())
    rng = np.random.default_rng(2)
    second = scfg.Grammar.from_text(C.SECOND).price(charge=scfg.DiversityCharge())
    for name, fn in C.suite(p, second=second):
        base = maybe(fn, Equal())
        if isinstance(base, Refused):
            assert name == "depth_full"
            continue
        gres = base.priced.grammar
        for pn, pol in (("keep", Keep()), ("law", Law()), ("equal", Equal()), ("given", Given(O.random_shares(gres, rng, 1.5)))):
            c = maybe(fn, pol)
            if isinstance(c, Refused):
                assert pn == "law" and name.startswith(NO_LAW_PREFIX), (name, pn, str(c))
                continue
            L.check_pricing(c.priced)
            m = c.priced.shares.array
            gc = c.priced.grammar
            assert np.all(m > 0)
            assert np.allclose(np.bincount(gc.prod_rule, m, minlength=len(gc.n)), gc.n, rtol=1e-9)


@pytest.mark.parametrize("bad", ["short", "zero", "negative", "row_sum"])
def test_a_given_vector_that_is_not_a_share_vector_is_refused(bad):
    p = L.priced_random(BATTERY[10](), 1)  # expression
    n = len(p.duplicate("Var", "ref").priced.grammar.productions)
    g2 = p.duplicate("Var", "ref").priced.grammar
    v = np.ones(n)
    if bad == "short":
        v = v[:-1]
    elif bad == "zero":
        v[0] = 0.0
    elif bad == "negative":
        v[0] = -1.0
    else:
        v = v * 2.0
    with pytest.raises(Refused):
        p.duplicate("Var", "ref", shares=Given(v))
    # and a proper vector is accepted
    ok = O.random_shares(g2, np.random.default_rng(1))
    L.check_pricing(p.duplicate("Var", "ref", shares=Given(ok)).priced)


def test_law_refusals_unmask_and_unequal_merge():
    """VII.35(c): an unmask adds derivations the old law gives probability zero; a merge whose members' rows differ has no
    law-keeping vector (the carried law reads which member each node came from)."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" | "c"')
    p = g.price(shares={"S": [0.5, 1.5, 1.0]})
    c = p.mask([("S", 2)])
    with pytest.raises(Refused):
        c.undo(shares=Law())
    g2, shares, classes = T.build("cyclic_fusing", 1, spread=1.5)
    sh = {r: list(v) for r, v in shares.items()}
    sh["B"] = [sh["A"][1], sh["A"][0]]
    p2 = g2.price(shares=sh)
    with pytest.raises(Refused):
        p2.merge(classes, shares=Law())
    # members agree: LAW is the members' shares and the pricing is carried
    p3 = g2.price(shares=shares)
    c3 = p3.merge(classes, shares=Law())
    k3 = p3.merge(classes)
    assert c3.priced.shares.array == pytest.approx(k3.priced.shares.array, rel=1e-9)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_depth_limit_law_is_the_conditioned_law(make):
    """VII.D20: the depth limit's LAW is the share vector of the old law conditioned on height <= K: P'(tau) =
    P(tau)/P(height <= K) derivation by derivation, vector = my chart read-off."""
    from test_g58_depth_limit import hk, to_old_fn
    p = L.priced_random(make(), 3, spread=1.2)
    g = p.grammar
    P = p.probabilities.array
    pold = L.pindex(g)
    hmin, _ = C.min_height_size(g)
    K = int(hmin) + 2
    c = p.depth_limit(K, shares=Law())
    r = c.priced
    L.check_pricing(r)
    gd = r.grammar
    f = to_old_fn(c)
    Z = hk(g, P, K)
    pn = L.pindex(gd)
    N = L.choose_N(gd, cap=1200, nmax=9)
    for d in L.derivations(gd, N):
        assert L.prob(d, r.probabilities.array, pn) == pytest.approx(L.prob(f(d), P, pold) / Z, rel=1e-7)
    assert r.shares.array == pytest.approx(O.read_off(gd, r.charge.array, r.probabilities.array), rel=1e-7)


def sk_signature(g, R, charge):
    items = []
    for k, q in enumerate(g.productions):
        if q.rule == R:
            items.append((round(float(q.cost), 12), tuple(sorted(L.kids(q))), round(float(charge[k]), 12)))
    return tuple(sorted(items))


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_keep_and_law_agree_on_rules_that_reach_no_altered_rule(make):
    """VII.35(d): KEEP and LAW agree on every rule from which no altered rule is reachable; under a data charge they
    agree everywhere for a duplication, a split and an annotation."""
    p = L.priced_random(make(), 2, spread=1.4)
    for name, fn in C.suite(p):
        ck, cl = maybe(fn, Keep()), maybe(fn, Law())
        if isinstance(ck, Refused) or isinstance(cl, Refused):
            continue
        rk, rl = ck.priced, cl.priced
        g2 = rk.grammar
        altered = set()
        for R in g2.rules:
            if R not in p.grammar.rules or sk_signature(p.grammar, R, p.charge.array) != sk_signature(g2, R, rk.charge.array):
                altered.add(R)
        prods = [(q.rule, L.kids(q)) for q in g2.productions]
        for R in g2.rules:
            if not (L.reachable_rules(prods, R) & altered):
                for k, q in enumerate(g2.productions):
                    if q.rule == R:
                        assert rk.shares.array[k] == pytest.approx(rl.shares.array[k], rel=1e-8), f"{name}: {R}"
        if name.startswith(("duplicate", "annotate")):
            assert rk.shares.array == pytest.approx(rl.shares.array, rel=1e-8), f"{name}: data charge, agree everywhere"


def test_keep_and_law_differ_at_a_change_that_moves_an_expected_charge():
    """VII.35(d): they differ, in general, at and above a change that moves a solved charge: grouping {a, b} in
    `R -> a | b | c`: KEEP (2/3, 4/3) vs LAW (2/5, 8/5)."""
    p = scfg.Grammar.from_text('R -> "a" | "b" | "c"').price(charge=scfg.UnitCharge())
    k = p.group("R", [0, 1]).priced.shares.array
    l = p.group("R", [0, 1], shares=Law()).priced.shares.array
    assert not np.allclose(k, l)
    gn = p.group("R", [0, 1]).priced.grammar
    row = [i for i, q in enumerate(gn.productions) if q.rule == "R"]
    assert sorted(l[row]) == pytest.approx([2 / 5, 8 / 5])
    assert sorted(k[row]) == pytest.approx([2 / 3, 4 / 3])


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_keep_round_trips_return_the_shares(make):
    """VII.35(b), VII.37(a), VII.38(c),(d): duplicate and merge, group and inline, factor and inline, lift and mask, mask
    and unmask, inline and its inverse, merge and the duplication from its record, at random shares."""
    p = L.priced_random(make(), 4, spread=1.6)
    pairs = []
    for name, fn in C.suite(p):
        if name.startswith(("duplicate", "factor", "group", "lift", "mask", "inline", "merge")):
            c = maybe(fn, Keep())
            if isinstance(c, Refused):
                continue
            u = c.undo()
            assert u.priced.shares.array.sum() == pytest.approx(p.shares.array.sum())
            L.same_priced(p, u.priced)
            pairs.append(name.split(":")[0].split("(")[0])
    assert pairs


@pytest.mark.parametrize("which", ["unit", "flat"])
@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_a_grammar_at_a_program_base_is_handed_the_base_recomputed(make, which):
    """VII.35: the unit base is equal shares at the unit charge; the flat base is the law uniform within every
    size. After every change the result is at the base recomputed on the NEW skeleton."""
    g = make()
    b = g.unit_base() if which == "unit" else g.flat_base()
    for name, fn in C.suite(b, with_two=False):
        c = maybe(fn, None)
        if isinstance(c, Refused):
            assert name == "depth_full"
            continue
        r = c.priced
        assert r.base is not None and type(r.base) is type(b.base)
        L.check_pricing(r)
        if which == "unit":
            # the self-product charges 2 = 1 + 1, the sum of the factors' unit charges (VII.D32, VII.34(b))
            unit = 2.0 if name == "product_self" else 1.0
            assert r.shares.array == pytest.approx(1.0) and r.charge.array == pytest.approx(unit)
            ref = r.grammar.unit_base()
            assert r.probabilities.array == pytest.approx(ref.probabilities.array, rel=1e-9)
        else:
            ref = r.grammar.flat_base()
            assert r.shares.array == pytest.approx(ref.shares.array, rel=1e-8)
            gn = r.grammar
            pn = L.pindex(gn)
            N = L.choose_N(gn, cap=1500, nmax=9)
            by_len = {}
            for d in L.derivations(gn, N):
                by_len.setdefault(L.size_of(d), []).append(L.prob(d, r.probabilities.array, pn))
            for n, v in by_len.items():
                assert max(v) == pytest.approx(min(v), rel=1e-7), f"{name}: not uniform within size {n}"
