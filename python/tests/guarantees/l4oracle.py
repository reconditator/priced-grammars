"""Independent oracles for the L4 guarantee tests (structure change, Chapters 7 and 8).

Written from the statements of Chapters 7 and 8 on top of the numerical views a
`Grammar` documents (`n`, `C`, `prod_rule`, `productions`, `rules`, `start_index`) and of `oracle.py` (my own fixed
point, output, chart read-off). Nothing here calls a structure-change, solver, pricing or chart routine of the library.

* an enumerator of the derivations of any grammar by size (nested tuples `(rule, production index, children)`),
  with the probability, size and accumulated charge of a derivation computed by my own arrays;
* an isomorphism finder between two grammars (start to start, production data preserved) and a field-by-field
  comparison of two priced grammars along it ("the same priced grammar up to renaming");
* my own tree maps of FACTOR, GROUP and INLINE (both directions) and a validity check of a derivation;
* the gate (reachable rules all productive), my own mask / restriction, my own coarsest merge (partition
  refinement), the conditional law of a mask, a synchronised-pair table for PRODUCT.

Conventions as in `oracle.py`: rules and productions in the grammar's order; `gamma`, `m`, `P` are arrays over
productions; a derivation is a nested tuple `(rule_name, production_index_within_rule, (children...))`.
"""

from __future__ import annotations

import itertools
import os
import sys
import zlib
from collections import Counter, defaultdict

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import oracle as O  # noqa: E402
from l1oracle import Brute, child_rules, prods_of, sig, size_of  # noqa: E402, F401  (sig: re-exported to the tests)

import scfg  # noqa: E402
from scfg import Grammar, Ref  # noqa: E402


# --------------------------------------------------------------------------------------- building
def kids(prod):
    """The rule names a production references, in body order."""
    return [x.name for x in prod.body if isinstance(x, Ref)]


def rebuild(g, cost_of=None, keep=None, start=None):
    """A `Grammar` with the same rules and productions as `g` (optionally with the cost of production k replaced by
    `cost_of[k]`, and only the productions k in `keep`). Costs are the data of the step charge, so a random
    `cost_of` is a random positive data charge `1 + cost`."""
    rules = {}
    for k, p in enumerate(g.productions):
        if keep is not None and k not in keep:
            continue
        c = p.cost if cost_of is None else float(cost_of[k])
        meta = {"cost": c}
        if p.label is not None:
            meta["label"] = p.label
        rules.setdefault(p.rule, []).append((tuple(p.body), meta))
    return Grammar(rules, start=start or g.rules[g.start_index])


def randomized(g, seed, hi=3.0):
    """`g` with random costs in [0, hi] on every production (a random data charge `1 + cost`)."""
    rng = np.random.default_rng([seed, zlib.crc32(g.to_text().encode())])
    return rebuild(g, cost_of=rng.uniform(0.0, hi, len(g.productions)))


def priced_random(g, seed, equal=False, spread=1.0, hi=3.0):
    """A library priced grammar of `g` with random costs and random shares (or equal shares)."""
    gr = randomized(g, seed, hi)
    rng = np.random.default_rng([seed, 7, zlib.crc32(g.to_text().encode())])
    if equal:
        return gr.price()
    return gr.price(shares=O.random_shares(gr, rng, spread))


def arrays(p):
    """(gamma, m, Γ̄, Γ̄(·), P) of a library pricing, as arrays."""
    return O.lib_arrays(p)


class _Cut:
    """The cut skeleton of a grammar (II.D13): only references inside the production's own component are kept."""

    def __init__(self, g):
        self.n, self.prod_rule, self.rules, self.productions = g.n, g.prod_rule, g.rules, g.productions
        comp = {}
        for ci, (c, _) in enumerate(O.components(g)):
            for r in c:
                comp[r] = ci
        C = np.array(g.C, dtype=float)
        for k in range(C.shape[0]):
            for S in range(C.shape[1]):
                if comp[S] != comp[g.prod_rule[k]]:
                    C[k, S] = 0.0
        self.C = C
        self.start_index = g.start_index


def cut_grammar(g):
    return _Cut(g)


def is_component_supplied(p):
    return isinstance(getattr(p, "family", None), scfg.ComponentCharge)


def check_pricing(p, rtol=1e-9, cut=None):
    """The library pricing `p` is a safe priced grammar by my own oracle (G1, G2, G7 at its charge and shares):
    positive charge, shares positive summing to n_R, Γ̄ my fixed point, P my output, rows proper, rho < 1.
    For a component-supplied family (cut pricing, II.D13) the oracle runs on the cut skeleton. Returns my (Γ̄, P)."""
    g = p.grammar
    if cut is None:
        cut = is_component_supplied(p)
    go = cut_grammar(g) if cut else g
    gamma, m, gbar, gbar_prod, P = arrays(p)
    assert np.all(gamma > 0), "charge not positive"
    assert np.all(m > 0), "shares not positive"
    tot = np.bincount(g.prod_rule, m, minlength=len(g.n))
    assert np.allclose(tot, g.n, rtol=1e-9), f"shares do not sum to the production counts: {tot} vs {g.n}"
    Wo = O.solve_fixed_point(go, gamma, m)
    Po, wo = O.output(go, gamma, m, Wo)
    assert O.rel(gbar, Wo) < rtol, f"solved charges differ from my fixed point: {O.rel(gbar, Wo)}"
    assert O.rel(P, Po) < rtol, f"pricing output differs from mine: {O.rel(P, Po)}"
    assert np.allclose(np.bincount(g.prod_rule, P, minlength=len(g.n)), 1.0, atol=1e-10)
    assert O.rho(O.mean_matrix(go, Po)) < 1.0 - 1e-12
    return Wo, Po


# ----------------------------------------------------------------------------------- enumeration
def counts_by_size(g, N, start=None):
    """cnt[R][n] = number of derivations of rule R with n nodes, n <= N (exact integers, my own DP)."""
    ks = child_rules(g)
    pr = prods_of(g)
    names = list(g.rules)
    cnt = {R: [0] * (N + 1) for R in names}
    for n in range(1, N + 1):
        for R in names:
            tot = 0
            for pi in pr[R]:
                kk = ks[pi]
                if not kk:
                    tot += 1 if n == 1 else 0
                    continue
                # coefficient of x^(n-1) in prod F_k
                poly = {0: 1}
                for S in kk:
                    new = defaultdict(int)
                    for a, ca in poly.items():
                        for b in range(1, n):
                            if a + b <= n - 1 and cnt[S][b]:
                                new[a + b] += ca * cnt[S][b]
                    poly = new
                tot += poly.get(n - 1, 0)
            cnt[R][n] = tot
    return cnt


def total_upto(g, N, start=None):
    cnt = counts_by_size(g, N)
    s = start or g.rules[g.start_index]
    return sum(cnt[s][1 : N + 1])


def choose_N(g, cap=3000, nmax=12, start=None, nmin=1):
    """The largest N <= nmax with at most `cap` derivations of at most N nodes from the start."""
    best = nmin
    for N in range(nmin, nmax + 1):
        if total_upto(g, N, start) <= cap:
            best = N
        else:
            break
    return best


def derivations(g, N, start=None):
    """Every derivation from `start` (default: the start rule) with at most N nodes, as nested tuples."""
    b = Brute(g)
    s = start or g.rules[g.start_index]
    out = []
    for n in range(1, N + 1):
        out.extend(b.der(s, n))
    return out


def pindex(g):
    """{(rule, index): position in the grammar's production order}."""
    return {(p.rule, p.index): k for k, p in enumerate(g.productions)}


def prob(d, P, pidx):
    """P(tau) = product over nodes of P(p|R)."""
    r = P[pidx[(d[0], d[1])]]
    for c in d[2]:
        r *= prob(c, P, pidx)
    return r


def accumulated(d, gamma, pidx):
    """Accumulated charge: the sum of gamma over the nodes."""
    r = gamma[pidx[(d[0], d[1])]]
    for c in d[2]:
        r += accumulated(c, gamma, pidx)
    return r


def surcharge(d, g, pidx):
    """Accumulated cost data (the surcharge): the sum of cost over the nodes."""
    r = g.productions[pidx[(d[0], d[1])]].cost
    for c in d[2]:
        r += surcharge(c, g, pidx)
    return r


def height(d):
    return 1 + max((height(c) for c in d[2]), default=0)


def uses(d, key):
    """Number of nodes applying production key (rule, index)."""
    return (1 if (d[0], d[1]) == key else 0) + sum(uses(c, key) for c in d[2])


def valid(g, d):
    """d is a derivation of g: its rule exists, its production index is in range, its children's rules are the
    production's references in order."""
    if d[0] not in g.rules:
        return False
    ps = [p for p in g.productions if p.rule == d[0]]
    if not (0 <= d[1] < len(ps)):
        return False
    kk = kids(ps[d[1]])
    if len(kk) != len(d[2]):
        return False
    return all(c[0] == r and valid(g, c) for c, r in zip(d[2], kk))


def sizes_multiset(ds):
    return Counter(size_of(d) for d in ds)


# ----------------------------------------------------------------------------------- isomorphism
def _prod_sig(p, colour_of):
    return (round(float(p.cost), 12), p.label, tuple(sorted(colour_of(r) for r in kids(p))))


def _wl_colours(gs, rounds=None):
    """Joint colour refinement over several grammars (rules only): colours comparable across grammars."""
    col = {}
    for gi, g in enumerate(gs):
        for r in g.rules:
            col[(gi, r)] = 0
    for _ in range(rounds or 2 + max(len(g.rules) for g in gs)):
        new = {}
        for gi, g in enumerate(gs):
            by_rule = defaultdict(list)
            for p in g.productions:
                by_rule[p.rule].append(_prod_sig(p, lambda r, gi=gi: col[(gi, r)]))
            for r in g.rules:
                new[(gi, r)] = (col[(gi, r)], tuple(sorted(by_rule[r])))
        ids = {}
        for k in sorted(new, key=lambda k: repr(new[k])):
            ids.setdefault(new[k], len(ids))
        new = {k: ids[v] for k, v in new.items()}
        if len(set(new.values())) == len(set(col.values())) and _same_partition(col, new):
            col = new
            break
        col = new
    return col


def _same_partition(a, b):
    ka = {}
    for k in a:
        ka.setdefault(a[k], set()).add(k)
    kb = {}
    for k in b:
        kb.setdefault(b[k], set()).add(k)
    return sorted(map(sorted, ka.values())) == sorted(map(sorted, kb.values()))


def isomorphism(g1, g2):
    """A rule bijection g1 -> g2 (start to start) carrying every production to one of the same cost, label and
    multiset of referenced rules, or None. Tokens and the order of references are not modelled."""
    if len(g1.rules) != len(g2.rules) or len(g1.productions) != len(g2.productions):
        return None
    col = _wl_colours([g1, g2])
    s1, s2 = g1.rules[g1.start_index], g2.rules[g2.start_index]
    if col[(0, s1)] != col[(1, s2)]:
        return None
    if Counter(col[(0, r)] for r in g1.rules) != Counter(col[(1, r)] for r in g2.rules):
        return None

    def full_check(mp):
        def multiset(g, f):
            return Counter((f(p.rule), round(float(p.cost), 12), p.label, tuple(sorted(f(r) for r in kids(p))))
                           for p in g.productions)
        return multiset(g1, lambda r: mp[r]) == multiset(g2, lambda r: r)

    order = [s1] + [r for r in g1.rules if r != s1]
    cand = {r: [x for x in g2.rules if col[(1, x)] == col[(0, r)]] for r in order}
    mp = {s1: s2}
    used = {s2}

    def rec(i):
        if i == len(order):
            return full_check(mp)
        r = order[i]
        if r in mp:
            return rec(i + 1)
        for x in cand[r]:
            if x in used:
                continue
            mp[r] = x
            used.add(x)
            if rec(i + 1):
                return True
            del mp[r]
            used.discard(x)
        return False

    return dict(mp) if rec(0) else None


def _rule_items(p, gbar, iso, gamma, m, P, gbar_prod):
    g = p.grammar
    by = defaultdict(list)
    for k, q in enumerate(g.productions):
        key = (iso[q.rule], round(float(q.cost), 12), q.label, tuple(sorted(iso[r] for r in kids(q))))
        by[key].append((float(gamma[k]), float(m[k]), float(P[k]), float(gbar_prod[k])))
    return by


def same_priced(p1, p2, rtol=1e-8, check_shares=True):
    """p1 and p2 are the same priced grammar up to renaming: an isomorphism of the skeletons with production
    data, and along it the charge, the shares (optionally), the solved charges and the pricing output agree
    rule by rule and production by production. Returns the isomorphism."""
    iso = isomorphism(p1.grammar, p2.grammar)
    assert iso is not None, "the skeletons are not isomorphic (start to start, production data kept)"
    g1, g2 = p1.grammar, p2.grammar
    gm1, m1, gbar1, gbar_prod1, P1 = arrays(p1)
    gm2, m2, gbar2, gbar_prod2, P2 = arrays(p2)
    for r in g1.rules:
        a = gbar1[g1.rules.index(r)]
        b = gbar2[g2.rules.index(iso[r])]
        assert abs(a - b) <= rtol * max(abs(a), abs(b)), f"solved charge of {r}: {a} vs {b}"
    A = _rule_items(p1, gbar1, iso, gm1, m1, P1, gbar_prod1)
    ident = {r: r for r in g2.rules}
    B = _rule_items(p2, gbar2, ident, gm2, m2, P2, gbar_prod2)
    assert set(A) == set(B)
    for key in A:
        la, lb = sorted(A[key]), sorted(B[key])
        assert len(la) == len(lb)
        for ta, tb in zip(la, lb):
            names = ("charge", "shares", "P", "solved charge through")
            for nm, x, y in zip(names, ta, tb):
                if nm == "shares" and not check_shares:
                    continue
                assert abs(x - y) <= rtol * max(abs(x), abs(y)), f"{nm} at {key}: {x} vs {y}"
    return iso


def same_skeleton(g1, g2):
    return isomorphism(g1, g2) is not None


# ----------------------------------------------------------------------------------- gate, mask
def productive_rules(prods):
    """prods: list of (rule, [child rules]); the productive rules (least fixed point)."""
    prod = set()
    changed = True
    while changed:
        changed = False
        for r, ks in prods:
            if r not in prod and all(k in prod for k in ks):
                prod.add(r)
                changed = True
    return prod


def reachable_rules(prods, start):
    seen = {start}
    stack = [start]
    while stack:
        r = stack.pop()
        for rr, ks in prods:
            if rr == r:
                for k in ks:
                    if k not in seen:
                        seen.add(k)
                        stack.append(k)
    return seen


def gate_after_mask(g, masked_keys):
    """My gate: after deleting the productions `masked_keys` {(rule, i)} and pruning rules the start no longer
    reaches, every reachable rule can finish. Returns the set of kept production positions, or None (refused)."""
    keep = [k for k, p in enumerate(g.productions) if (p.rule, p.index) not in masked_keys]
    prods = [(g.productions[k].rule, kids(g.productions[k])) for k in keep]
    s = g.rules[g.start_index]
    reach = reachable_rules(prods, s)
    keep = [k for k in keep if g.productions[k].rule in reach]
    prods = [(g.productions[k].rule, kids(g.productions[k])) for k in keep]
    prod = productive_rules(prods)
    if not reach <= prod:
        return None
    return keep


def masked_grammar(g, keep):
    """The skeleton the mask must produce: the kept productions, production data kept (names unchanged)."""
    return rebuild(g, keep=set(keep))


def conditional_mask_law(g, P, keep):
    """The old law conditioned on using only kept productions, as rows: Q(p|R) ~ P(p|R) prod beta(child) / beta(R),
    beta(R) = probability a derivation from R uses only kept productions (least fixed point). Returns (Q over the
    productions of g, zero off the kept ones; beta)."""
    ks = child_rules(g)
    names = list(g.rules)
    idx = {r: i for i, r in enumerate(names)}
    kept = set(keep)
    beta = np.zeros(len(names))
    for _ in range(100000):
        new = np.zeros(len(names))
        for k in kept:
            p = g.productions[k]
            new[idx[p.rule]] += P[k] * np.prod([beta[idx[c]] for c in ks[k]] or [1.0])
        if np.max(np.abs(new - beta)) < 1e-16:
            beta = new
            break
        beta = new
    Q = np.zeros(len(P))
    for k in kept:
        p = g.productions[k]
        Q[k] = P[k] * np.prod([beta[idx[c]] for c in ks[k]] or [1.0]) / beta[idx[p.rule]]
    return Q, beta


# ----------------------------------------------------------------------------------- tree maps
def corr_map(change):
    """The derivation map induced by a change's production correspondence (new key -> the one old key): a
    function sending a derivation (nested tuple) of the result to the tuple of old productions at the same shape.
    Valid for the changes whose correspondence is single-valued on every production the derivations use
    (duplicate, split, annotate, mask, depth limit, constrain below the root, merge preimage not needed)."""
    corr = dict(change.correspondence)

    def f(d):
        olds = corr[(d[0], d[1])]
        assert len(olds) == 1, f"correspondence of {(d[0], d[1])} is {olds}"
        return (olds[0][0], olds[0][1], tuple(f(c) for c in d[2]))

    return f


# ------------------------------------------------------------------------------- coarsest merge
def coarsest_partition(g, respect_components=False):
    """My E*: start alone, the other rules one class, split until every class is made of twins (a bijection of
    productions pairing equal data and equal class profiles). Returns {rule: class id}."""
    names = list(g.rules)
    s = g.rules[g.start_index]
    comp = {}
    if respect_components:
        for ci, (c, _) in enumerate(O.components(g)):
            for r in c:
                comp[names[r]] = ci
    cls = {r: (0 if r == s else 1) for r in names}
    if respect_components:
        cls = {r: (cls[r], comp[r]) for r in names}
    while True:
        by = defaultdict(list)
        for p in g.productions:
            by[p.rule].append((round(float(p.cost), 12), p.label, tuple(sorted(Counter(cls[k] for k in kids(p)).items()))))
        new = {r: (cls[r], tuple(sorted(by[r]))) for r in names}
        ids = {}
        for r in names:
            ids.setdefault(new[r], len(ids))
        new = {r: ids[new[r]] for r in names}
        if len(set(new.values())) == len(set(cls.values())) and _same_part({k: cls[k] for k in names}, new):
            return new
        cls = new


def _same_part(a, b):
    ka, kb = defaultdict(set), defaultdict(set)
    for k in a:
        ka[a[k]].add(k)
    for k in b:
        kb[b[k]].add(k)
    return sorted(map(sorted, ka.values())) == sorted(map(sorted, kb.values()))


def quotient_grammar(g, cls):
    """The merged grammar G/E: classes as rules, the productions of one representative (data kept), references
    counted per class."""
    names = list(g.rules)
    rep = {}
    for r in names:
        rep.setdefault(cls[r], r)
    label = {c: f"C{c}" for c in rep}
    rules = {}
    for c, r in rep.items():
        alts = []
        for p in g.productions:
            if p.rule != r:
                continue
            body = tuple(Ref(label[cls[x.name]]) if isinstance(x, Ref) else x for x in p.body)
            meta = {"cost": p.cost}
            if p.label is not None:
                meta["label"] = p.label
            alts.append((body, meta))
        rules[label[c]] = alts
    start = label[cls[g.rules[g.start_index]]]
    ordered = {start: rules[start]}
    for k, v in rules.items():
        ordered.setdefault(k, v)
    return Grammar(ordered, start=start)


# ---------------------------------------------------------------------------- products (G77)
def sync_pairs_arity(g1, g2, limit=None, rng=None, density=1.0):
    """Every pair (key1, key2) of productions with the same number of references (identity bijection of references)."""
    out = []
    for p in g1.productions:
        for q in g2.productions:
            if len(kids(p)) == len(kids(q)):
                if density >= 1.0 or (rng is not None and rng.random() < density):
                    out.append(((p.rule, p.index), (q.rule, q.index)))
    return out


def synced_derivations(g1, g2, pairs, N):
    """All synchronised pairs of derivations (tau1, tau2), same shape under the pairs (identity map of references), at
    most N nodes, as {(tau1, tau2)}. My own recursion on (rule1, rule2, size)."""
    ks1, ks2 = {}, {}
    for p in g1.productions:
        ks1[(p.rule, p.index)] = kids(p)
    for q in g2.productions:
        ks2[(q.rule, q.index)] = kids(q)
    by_rules = defaultdict(list)
    for (a, b) in pairs:
        by_rules[(a[0], b[0])].append((a, b))
    memo = {}

    def der(r1, r2, n):
        if (r1, r2, n) in memo:
            return memo[(r1, r2, n)]
        out = []
        if n >= 1:
            for (a, b) in by_rules.get((r1, r2), []):
                c1, c2 = ks1[a], ks2[b]
                if not c1:
                    if n == 1:
                        out.append(((a[0], a[1], ()), (b[0], b[1], ())))
                    continue
                from l1oracle import compositions
                for comp in compositions(n - 1, len(c1)):
                    lists = [der(x, y, s) for x, y, s in zip(c1, c2, comp)]
                    if any(not L for L in lists):
                        continue
                    for combo in itertools.product(*lists):
                        out.append(((a[0], a[1], tuple(t[0] for t in combo)),
                                    (b[0], b[1], tuple(t[1] for t in combo))))
        memo[(r1, r2, n)] = out
        return out

    s1, s2 = g1.rules[g1.start_index], g2.rules[g2.start_index]
    res = []
    for n in range(1, N + 1):
        res.extend(der(s1, s2, n))
    return res


def sync_probability(g1, P1, g2, P2, pairs):
    """Z(R1, R2) = sum over (p1,p2) in the pairs of P1 P2 prod Z(children), least fixed point (my own)."""
    pi1, pi2 = pindex(g1), pindex(g2)
    ks1 = {(p.rule, p.index): kids(p) for p in g1.productions}
    ks2 = {(q.rule, q.index): kids(q) for q in g2.productions}
    Z = defaultdict(float)
    for _ in range(100000):
        new = defaultdict(float)
        for (a, b) in pairs:
            t = P1[pi1[a]] * P2[pi2[b]]
            for x, y in zip(ks1[a], ks2[b]):
                t *= Z[(x, y)]
            new[(a[0], b[0])] += t
        diff = max([abs(new[k] - Z[k]) for k in set(new) | set(Z)] or [0.0])
        Z = new
        if diff < 1e-16:
            break
    return Z


# ------------------------------------------------------------------------------- misc oracles
def visits_from_start(g, P):
    """v = 𝟙_s + M^T v by my own linear solve."""
    M = O.mean_matrix(g, P)
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    return np.linalg.solve(np.eye(len(g.n)) - M.T, e)
