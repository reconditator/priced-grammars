"""G36 -- after a change, the solver warm-started from the carried solved charges converges to the new fixed point.

Guarantee G36 (quoted):

    "After a change, the solver warm-started from the carried solved charges converges to the new fixed point."

(III.19, with VII.5 as its instances: (a) the rules that reach no changed rule keep Γ̄' = Γ̄; the rest re-solves;
(b) from the carried solved charges, extended by any nonnegative values on new rules, every fair iteration converges
to Γ̄'; (d) whenever a change raises any solved charge the carried state fails the supersolution test Phi'(x) <= x;
VII.5(a) after a duplication or annotation at the refined shares the carried charges ARE the new fixed point;
VII.5(b) after ADDing one production q at a rule R (a one-block lift) at equal shares the carried Γ̄ is a
supersolution iff γ_{Γ̄}(q) <= Γ̄(R), a subsolution iff γ_{Γ̄}(q) >= Γ̄(R), hence Γ̄' <= Γ̄ resp. Γ̄' >= Γ̄, and Γ̄' = Γ̄ iff
γ_{Γ̄}(q) = Γ̄(R).)

Oracles: my own Picard iteration of Phi' from the carried state, my own supersolution test, my fixed point,
my definition of "changed" (a rule is changed if it is new or the multiset of its productions' (data, references,
charge, share) differs; V_sol = the rules that reach no changed rule), and the library's public warm start
`Grammar.price(..., warm_start=...)` (a state per rule). Run over every change of the suite (`l4changes.suite`) on every
battery shape, at KEEP shares (so only altered rows change) and random charges; the carried state is Γ̄ on the rules
that survive by name, extended by 0, by 1, by max Γ̄, and by random nonnegative values.
"""

import l4changes as C
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg.structure import Annotate, Equal

ids = [f.__name__ for f in BATTERY]


def carried_state(p_old, p_new, fill):
    """Γ̄ of the old pricing on the rules the new grammar shares by name; `fill` on the new rules."""
    out = np.empty(len(p_new.grammar.rules))
    for i, R in enumerate(p_new.grammar.rules):
        out[i] = p_old.solved_charge.array[p_old.grammar.rules.index(R)] if R in p_old.grammar.rules else fill
    return out


def row_signature(p, R):
    g = p.grammar
    items = []
    for k, q in enumerate(g.productions):
        if q.rule == R:
            items.append((round(float(q.cost), 12), tuple(sorted(L.kids(q))), round(float(p.charge.array[k]), 12),
                          round(float(p.shares.array[k]), 12)))
    return tuple(sorted(items))


def changed_set(p_old, p_new):
    """Rules of p_new that are changed (new, or differently priced rows)."""
    out = set()
    for R in p_new.grammar.rules:
        if R not in p_old.grammar.rules or row_signature(p_old, R) != row_signature(p_new, R):
            out.add(R)
    return out


def v_sol(p_new, changed):
    prods = [(q.rule, L.kids(q)) for q in p_new.grammar.productions]
    out = set()
    for R in p_new.grammar.rules:
        if not (L.reachable_rules(prods, R) & changed):
            out.add(R)
    return out


def own_picard(g, gamma, m, x0, sweeps=60000, tol=1e-13):
    x = np.array(x0, dtype=float)
    for _ in range(sweeps):
        new = O.phi(g, gamma, m, x)
        if np.max(np.abs(new - x) / np.maximum(new, 1e-300)) < tol:
            return new
        x = new
    return x


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_warm_start_converges_to_the_new_fixed_point_after_every_change(make):
    p = L.priced_random(make(), 1, spread=1.2)
    rng = np.random.default_rng(4)
    for name, fn in C.suite(p):
        try:
            c = fn()
        except scfg.Refused:
            assert name == "depth_full"  # no derivation has every leaf at depth K (root at depth 1; VII.26(a): depth K − 1, root at 0)
            continue
        r = c.priced
        Wn, Pn = L.check_pricing(r)
        g2, gam2, m2 = r.grammar, r.charge.array, r.shares.array
        cut = L.is_component_supplied(r)
        go = L.cut_grammar(g2) if cut else g2
        for fill in (0.0, 1.0, float(p.solved_charge.array.max()), "random", "huge"):
            if fill == "random":
                x0 = carried_state(p, r, 0.0)
                x0 = np.where(np.array([R not in p.grammar.rules for R in g2.rules]), rng.uniform(0, 10, len(x0)), x0)
            elif fill == "huge":
                x0 = carried_state(p, r, 1e6)
            else:
                x0 = carried_state(p, r, fill)
            # the library's warm start converges to the fixed point
            w = g2.price(charge=gam2, shares=m2, warm_start=x0)
            assert w.solved_charge.array == pytest.approx(Wn, rel=1e-9), f"{name}: warm start from {fill}"
            # my own fair iteration (Picard sweeps of Phi') converges from the carried state
            x = own_picard(go, gam2, m2, x0)
            assert np.max(np.abs(x - Wn) / Wn) < 1e-8, f"{name}: Picard from the carried state ({fill})"


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_rules_reaching_no_changed_rule_keep_their_expected_charge(make):
    """III.19(a), VII.D3: Γ̄' = Γ̄ on V_sol, the rules that reach no changed rule."""
    p = L.priced_random(make(), 2, spread=1.2)
    for name, fn in C.suite(p):
        try:
            r = fn().priced
        except scfg.Refused:
            assert name == "depth_full"
            continue
        if L.is_component_supplied(r):
            continue
        ch = changed_set(p, r)
        for R in v_sol(r, ch):
            assert R in p.grammar.rules
            assert r.solved_charge.array[r.grammar.rules.index(R)] == pytest.approx(
                p.solved_charge.array[p.grammar.rules.index(R)], rel=1e-9), f"{name}: {R} reaches no changed rule"


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_a_raised_expected_charge_fails_the_supersolution_test(make):
    """III.19(d): whenever a change raises a solved charge (Γ̄' not <= Γ̄ on the carried rules) every carried state
    fails the supersolution test Phi'(x) <= x."""
    p = L.priced_random(make(), 3, spread=1.2)
    seen = 0
    for name, fn in C.suite(p):
        try:
            r = fn().priced
        except scfg.Refused:
            assert name == "depth_full"
            continue
        if L.is_component_supplied(r):
            continue
        g2, gam2, m2 = r.grammar, r.charge.array, r.shares.array
        carried = [i for i, R in enumerate(g2.rules) if R in p.grammar.rules]
        raised = any(r.solved_charge.array[i] > p.solved_charge.array[p.grammar.rules.index(g2.rules[i])] * (1 + 1e-9)
                     for i in carried)
        if not raised:
            continue
        seen += 1
        for fill in (0.0, 1.0, float(p.solved_charge.array.max())):
            x = carried_state(p, r, fill)
            assert np.any(O.phi(g2, gam2, m2, x) > x * (1 + 1e-12) + 1e-14), f"{name}: carried state passed the check"
    if seen == 0:
        pytest.skip("no change raised a solved charge on this shape")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_duplication_and_annotation_at_refined_shares_carry_the_fixed_point(make):
    """VII.5(a): after a duplication or annotation at the refined shares under the carried charge (passed as
    `shares=scfg.Law()`, the law-keeping vector; KEEP, the default, is checked to give the same vector), the carried
    charges are the new fixed point: zero iterations (Phi'(x) = x at the carried state x)."""
    p = L.priced_random(make(), 4, spread=1.3)
    g = p.grammar
    nonstart = [R for R in g.rules if g.rules[g.start_index] != R]
    cases = []
    for R in nonstart[:2]:
        for law, keep in ((p.duplicate(R, "ref", shares=scfg.Law()), p.duplicate(R, "ref")),
                          (Annotate({R: 2}).apply(p, shares=scfg.Law()), Annotate({R: 2}).apply(p))):
            assert np.allclose(law.priced.shares.array, keep.priced.shares.array, rtol=1e-10)
            cases.append(law)
    for c in cases:
        r = c.priced
        corr = dict(c.correspondence)
        x = np.empty(len(r.grammar.rules))
        for i, R in enumerate(r.grammar.rules):
            if R in g.rules:
                x[i] = p.solved_charge.array[g.rules.index(R)]
            else:  # a copy: the Γ̄ of the rule it copies, read off its first production
                k = [q for q in r.grammar.productions if q.rule == R][0]
                x[i] = p.solved_charge.array[g.rules.index(corr[(k.rule, k.index)][0][0])]
        assert O.phi(r.grammar, r.charge.array, r.shares.array, x) == pytest.approx(x, rel=1e-11)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_one_added_production_supersolution_iff_cheap(make):
    """VII.5(b): ADD one production q at R (a one-block lift) at equal shares: with γ_{Γ̄}(q) = gamma(q) + sum over the
    body of Γ̄, the carried Γ̄ is a supersolution iff γ_{Γ̄}(q) <= Γ̄(R), a subsolution iff γ_{Γ̄}(q) >= Γ̄(R); Γ̄' <= Γ̄ resp.
    Γ̄' >= Γ̄; Γ̄' = Γ̄ iff γ_{Γ̄}(q) = Γ̄(R)."""
    p = L.priced_random(make(), 5, equal=True)
    g = p.grammar
    gbar = p.solved_charge.array
    pool = C.sample_blocks(p, 4, seed=2)
    if not pool:
        pytest.skip("no block")
    met = []
    for blk in pool:
        c = p.lift(blk, shares=Equal())
        r = c.priced
        gl = r.grammar
        old = {(q.rule, q.index) for q in g.productions}
        newk = [k for k, q in enumerate(gl.productions) if (q.rule, q.index) not in old]
        assert len(newk) == 1
        k = newk[0]
        R = gl.productions[k].rule
        gamma_gbar_q = r.charge.array[k] + sum(gbar[g.rules.index(x)] for x in L.kids(gl.productions[k]))
        gbar_R = gbar[g.rules.index(R)]
        x = carried_state(p, r, 0.0)
        phi = O.phi(gl, r.charge.array, r.shares.array, x)
        Wn = r.solved_charge.array
        if gamma_gbar_q < gbar_R * (1 - 1e-12):
            assert np.all(phi <= x * (1 + 1e-12)), "supersolution"
            assert np.all(Wn <= x * (1 + 1e-9))
        elif gamma_gbar_q > gbar_R * (1 + 1e-12):
            assert np.all(phi >= x * (1 - 1e-12)), "subsolution"
            assert np.all(Wn >= x * (1 - 1e-9))
        else:
            assert Wn == pytest.approx(x, rel=1e-9)
        # Γ̄' = Γ̄ iff γ_{Γ̄}(q) = Γ̄(R)
        assert (np.allclose(Wn, x, rtol=1e-9)) == (abs(gamma_gbar_q - gbar_R) <= 1e-9 * gbar_R)
        neutral = gbar_R - (gamma_gbar_q - r.charge.array[k])  # the own charge at which q costs what its rule does
        if neutral > 1e-3 * gbar_R:
            fixed = g.price(charge=p.charge.array).lift(blk, shares=Equal(), new_charge=lambda new, own=neutral: own).priced
            assert fixed.charge.array[k] == neutral and fixed.solved_charge.array == pytest.approx(x, rel=1e-9)
            met.append(blk)
    assert met
