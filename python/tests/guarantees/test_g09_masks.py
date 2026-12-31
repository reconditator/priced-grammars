"""G9 -- masks: a restriction keeps G1-G8; keeping the production count instead over-reports.

Guarantee G9 (quoted):

    "A mask whose preconditioned surviving support is productive keeps G1–G8 on it; keeping the original production
    count instead (when the restriction is productive), at any share vector, over-reports the expected charge of its law exactly at the
    rules that can reach a masked production."

(Chapter 2, I.23: (a) the restricted charge has least charge >= γ_min; (b) the mask is preconditioned first, a rule the
start no longer reaches is an orphan, pruned and reported, and if the preconditioned restriction passes the gate it
is an admissible grammar; (c) if it fails the gate the mask is REFUSED, while a rule the mask both cuts off and
breaks is an orphan, not a refusal; (d) the production-count-kept operator has a unique fixed point Γ̄^A whose law
is proper, strictly positive, subcritical, and Γ̄^A - Γ̄^γ_{P^A} = sum_k M^k zeta with zeta(R) = (1 - k_R/n_R) Γ̄^A(R).
I.24: closed faces of the share simplex are masks: the pricing at shares m(eps) -> a closed vector converges to the
pricing of the mask, and diverges when the support is not productive. VII.D8: a mask is a skeleton
operation, never a zeroed probability; UNMASK restores the record and returns the original skeleton exactly.)

Oracles (written here and in `l4oracle.py`, none from the library): my own gate (prune what the start no longer
reaches, then every reachable rule must be productive), my own fixed point and pricing output for the masked
skeleton, my own production-count-kept operator and the series sum_k M^k zeta, the conditional law of the old law
given that only kept productions are used (a least-fixed-point `beta`), and an enumerator of derivations of both
grammars. Checked on every shape of the battery, at random charges (random data costs) and random shares:

  * REFUSED IFF my gate fails; the orphans reported are exactly the rules reachable before and not after;
  * an admissible mask is a safe priced grammar by my oracle, the skeleton is mine (productions kept, data kept),
    the charge is the old charge on the survivors, KEEP shares are the survivors' proportions rescaled to k_R;
  * a mask never raises the shape (VII.9(a));
  * production-count-kept over-reports exactly where a masked production is reachable, and the library's solved
    charge is the exact expected charge of its own law;
  * closed faces: eps -> 0 converges at rate eps to the mask's pricing, and diverges when the support is not
    productive;
  * LAW: the derivations of the mask are the old derivations using only kept productions, node for node, and the
    law is the old law conditioned on that set; the shares are what my chart reads off that law (the only vector);
  * UNMASK returns the priced grammar exactly (with and without orphans).
"""

import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import Equal, Given, Law


def mask_candidates(g, seed, n_random=6):
    """Every single production, then a few seeded random multi-production masks."""
    keys = [(p.rule, p.index) for p in g.productions]
    out = [[k] for k in keys]
    rng = np.random.default_rng([seed, 99])
    for _ in range(n_random):
        r = int(rng.integers(1, min(4, len(keys)) + 1))
        sel = sorted(rng.choice(len(keys), size=r, replace=False))
        out.append([keys[i] for i in sel])
    return out


def inst(make, seed=3, **kw):
    return L.priced_random(make(), seed, **kw)


KIND = {"acyclic": 0, "linear": 1, "branching": 2}


def kind_of_rule(g):
    out = {}
    for c, k in O.components(g):
        for r in c:
            out[g.rules[r]] = KIND[k]
    return out


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_refused_iff_gate_fails(make):
    """I.23(b),(c): the mask is refused exactly when a rule the start still reaches cannot finish; orphans (even
    broken ones) are pruned and reported, never refused."""
    p = inst(make)
    g = p.grammar
    for keys in mask_candidates(g, 1):
        keep = L.gate_after_mask(g, set(keys))
        if keep is None:
            with pytest.raises(Refused):
                p.mask(keys)
        else:
            c = p.mask(keys)
            before = set(L.reachable_rules([(q.rule, L.kids(q)) for q in g.productions], g.rules[g.start_index]))
            kept_rules = {g.productions[k].rule for k in keep}
            assert set(c.pruned) == before - kept_rules, (keys, c.pruned)
            assert set(c.priced.grammar.rules) == kept_rules


def test_orphan_and_broken_is_pruned_not_refused():
    """I.23(c): a rule the mask both cuts off from the start and leaves unable to finish is an orphan."""
    g = scfg.Grammar.from_text('S -> A | B\nA -> "a"\nB -> "x" | B S')
    p = g.price()
    c = p.mask([("S", 1), ("B", 0)])
    assert set(c.pruned) == {"B"}
    assert set(c.priced.grammar.rules) == {"S", "A"}
    with pytest.raises(Refused):  # B still reached through S -> B and no longer able to finish
        p.mask([("B", 0)])


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_admissible_mask_is_a_safe_priced_grammar(make):
    """I.23(a),(b): charge kept on the survivors (least charge >= γ_min), my skeleton, KEEP shares rescaled to k_R,
    G1/G2/G7 by my oracle, the shape never raised (VII.9(a)), at random charges and shares."""
    for seed in (1, 2):
        p = inst(make, seed, spread=1.5)
        g = p.grammar
        gamma, m = p.charge.array, p.shares.array
        kinds = kind_of_rule(g)
        for keys in mask_candidates(g, seed):
            keep = L.gate_after_mask(g, set(keys))
            if keep is None:
                continue
            c = p.mask(keys)
            r = c.priced
            L.check_pricing(r)
            assert L.same_skeleton(r.grammar, L.masked_grammar(g, keep))
            # the charge of G on the survivors, by name (names are kept by a mask)
            corr = dict(c.correspondence)
            gr = r.grammar
            pold = L.pindex(g)
            for k, q in enumerate(gr.productions):
                (old,) = corr[(q.rule, q.index)]
                assert r.charge.array[k] == pytest.approx(gamma[pold[old]], rel=1e-12)
            assert r.charge.array.min() >= gamma.min() - 1e-12
            # KEEP: survivors keep their proportions; each altered row is rescaled to k_R
            for R in gr.rules:
                ks = [k for k, q in enumerate(gr.productions) if q.rule == R]
                old_ids = [pold[corr[(gr.productions[k].rule, gr.productions[k].index)][0]] for k in ks]
                row = m[old_ids]
                expect = row * len(ks) / row.sum()
                assert r.shares.array[ks] == pytest.approx(expect, rel=1e-10)
            kinds_after = kind_of_rule(gr)
            for R in gr.rules:
                assert kinds_after[R] <= kinds[R], f"{R}: shape raised by a mask"


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_mask_is_not_a_zeroed_probability(make):
    """VII.D8: the masked productions are GONE from the skeleton (a skeleton operation); no production of the
    result has probability zero and every row sums to one over the survivors."""
    p = inst(make, 4)
    g = p.grammar
    for keys in mask_candidates(g, 4, 3):
        if L.gate_after_mask(g, set(keys)) is None:
            continue
        r = p.mask(keys).priced
        assert len(r.grammar.productions) <= len(g.productions) - 1
        assert np.all(r.probabilities.array > 0)
        assert np.allclose(np.bincount(r.grammar.prod_rule, r.probabilities.array), 1.0)


def count_kept_oracle(g_old, keep, gamma_old):
    """The production-count-kept operator (I.D13): m = 1 on the survivors, numerator n_R of the ORIGINAL grammar.
    Returns (Γ̄^A, P^A) on the old rules and old productions (P^A zero off the survivors)."""
    nR = len(g_old.n)
    keep = list(keep)
    mask = np.zeros(len(g_old.productions), dtype=bool)
    mask[keep] = True
    gbar = np.zeros(nR)
    for _ in range(100000):
        gbar_prod = gamma_old + g_old.C @ gbar
        s = np.bincount(g_old.prod_rule[mask], 1.0 / gbar_prod[mask], minlength=nR)
        new = np.where(s > 0, g_old.n / np.where(s > 0, s, 1.0), np.inf)
        if np.max(np.abs(new - gbar) / np.maximum(new, 1e-300)) < 1e-15:
            gbar = new
            break
        gbar = new
    gbar_prod = gamma_old + g_old.C @ gbar
    P = np.where(mask, gbar[g_old.prod_rule] / (g_old.n[g_old.prod_rule] * gbar_prod), 0.0)
    return gbar, P, mask


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_count_kept_over_reports_exactly_where_masked_is_reachable(make):
    """I.23(d) / G9: the production-count-kept law is a proper law, Γ̄^A - Γ̄^γ_{P^A} = (I - M)^-1 zeta with
    zeta(R) = (1 - k_R/n_R) Γ̄^A(R); it over-reports exactly at the rules that reach (under P^A) a rule with a
    masked production, and reports exactly elsewhere. The library's own solved charge is the exact expected charge of
    its law."""
    p = inst(make, 5, equal=True)
    g = p.grammar
    gamma = p.charge.array
    checked = 0
    for keys in mask_candidates(g, 5):
        keep = L.gate_after_mask(g, set(keys))
        if keep is None:
            continue
        kset = set(keep)
        if len(kset) == len(g.productions):
            continue
        # the count-kept operator is stated for a productive restriction of ALL rules (no pruning)
        prods = [(g.productions[k].rule, L.kids(g.productions[k])) for k in range(len(g.productions)) if
                 (g.productions[k].rule, g.productions[k].index) not in set(keys)]
        if L.productive_rules(prods) != set(g.rules):
            continue
        gbar, P, mask = count_kept_oracle(g, [k for k in range(len(g.productions))
                                           if (g.productions[k].rule, g.productions[k].index) not in set(keys)], gamma)
        assert np.allclose(np.bincount(g.prod_rule, P, minlength=len(g.n)), 1.0)
        M = O.mean_matrix(g, P)
        assert O.rho(M) < 1
        gbar_Q = O.expected_charge_of_law(g, gamma, P)
        kR = np.bincount(g.prod_rule[mask], minlength=len(g.n))
        zeta = (1 - kR / g.n) * gbar
        assert np.allclose(gbar - gbar_Q, np.linalg.solve(np.eye(len(g.n)) - M, zeta), rtol=1e-9, atol=1e-12)
        # reach under P^A: R reaches a rule with a masked production
        reach = O.reach_closure(M > 0)
        altered = kR < g.n
        for R in range(len(g.n)):
            reaches = bool(np.any(reach[R] & altered))
            if reaches:
                assert gbar[R] - gbar_Q[R] > 1e-12 * gbar[R], f"no over-report at {g.rules[R]}"
            else:
                assert abs(gbar[R] - gbar_Q[R]) <= 1e-9 * gbar[R], f"over-report at {g.rules[R]} that reaches no masked rule"
        # the library's restriction reports exactly (G3) at every rule it keeps
        r = p.mask(keys).priced
        Wl, Pl = r.solved_charge.array, r.probabilities.array
        El = O.expected_charge_of_law(r.grammar, r.charge.array, Pl)
        assert np.allclose(Wl, El, rtol=1e-9)
        checked += 1
    if checked == 0:
        pytest.skip("no productive restriction of every rule on this shape")


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_closed_face_limit_is_the_mask(make):
    """I.24(a),(b): shares m(eps) with eps on the masked productions converge, as eps -> 0, to the pricing of the
    mask at m' = (k_R/n_R) m-bar; (c) when the support is not productive max Γ̄ diverges. Checked at eps 1e-4, 1e-6,
    1e-8: errors shrink linearly in eps."""
    p0 = inst(make, 6, spread=1.0)
    g = p0.grammar
    gamma = p0.charge.array
    rng = np.random.default_rng(11)
    tested = 0
    for keys in mask_candidates(g, 6, 3):
        masked = np.array([(q.rule, q.index) in set(keys) for q in g.productions])
        if masked.all():
            continue
        # a masked row must keep a survivor
        if any(masked[g.prod_rule == R].all() for R in range(len(g.n))):
            continue
        base = np.exp(rng.normal(0, 1, len(g.productions)))
        base[masked] = 0.0
        mbar = base * g.n[g.prod_rule] / np.bincount(g.prod_rule, base, minlength=len(g.n))[g.prod_rule]
        prods = [(q.rule, L.kids(q)) for q, mk in zip(g.productions, masked) if not mk]
        productive = L.productive_rules(prods) == set(g.rules)

        def solved_charge_at(eps):
            m = np.where(masked, eps, mbar * (1 - 0.0))
            m = L_normalise(g, m)
            return O.solve_fixed_point(g, gamma, m)

        errs, gbar_maxes = [], []
        # the closed-face pricing: restriction with shares (k_R/n_R) mbar on the survivors, my own fixed point
        if productive:
            kR = np.bincount(g.prod_rule[~masked], minlength=len(g.n))
            mprime = mbar * (kR / g.n)[g.prod_rule]
            sub_nR = kR.astype(float)
            # fixed point of the restricted operator (numerator k_R, shares mprime on the survivors)
            gbar = np.zeros(len(g.n))
            for _ in range(100000):
                gbar_prod = gamma + g.C @ gbar
                s = np.bincount(g.prod_rule[~masked], mprime[~masked] / gbar_prod[~masked], minlength=len(g.n))
                new = sub_nR / s
                if np.max(np.abs(new - gbar) / new) < 1e-15:
                    gbar = new
                    break
                gbar = new
            for eps in (1e-4, 1e-6, 1e-8):
                errs.append(np.max(np.abs(solved_charge_at(eps) - gbar) / gbar))
            assert errs[0] < 5e-3 and errs[1] < errs[0] / 20 and errs[2] < errs[1] / 20, errs
            # and the library's mask at the closed face is the same pricing
            pe = g.price(charge=gamma, shares=L_normalise(g, np.where(masked, 1e-9, mbar)))
            c = pe.mask(sorted(keys))
            Wl = c.priced.solved_charge.array
            for ri, R in enumerate(c.priced.grammar.rules):
                assert Wl[ri] == pytest.approx(gbar[g.rules.index(R)], rel=1e-5)
        else:
            for eps in (1e-2, 1e-4, 1e-6):
                gbar_maxes.append(solved_charge_at(eps).max())
            assert gbar_maxes[1] > 5 * gbar_maxes[0] and gbar_maxes[2] > 5 * gbar_maxes[1], gbar_maxes
        tested += 1
    if tested == 0:
        pytest.skip("no closed face on this shape")


def L_normalise(g, w):
    tot = np.bincount(g.prod_rule, w, minlength=len(g.n))
    return w * g.n[g.prod_rule] / tot[g.prod_rule]


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
def test_mask_law_is_the_conditioned_law(make):
    """VII.35(c): at LAW the mask draws the old law conditioned on using only kept productions.
    The derivations of the result are exactly the old ones using only kept productions (an inclusion, node for
    node), P'(tau) = P(tau)/beta(s), and the shares are what my chart reads off that law."""
    for seed in (1, 2):
        p = inst(make, seed, spread=1.2)
        g = p.grammar
        gamma, m, gbar, gbar_prod, P = L.arrays(p)
        tested = 0
        for keys in mask_candidates(g, seed, 3):
            keep = L.gate_after_mask(g, set(keys))
            if keep is None or len(keep) == len(g.productions):
                continue
            c = p.mask(keys, shares=Law())
            r = c.priced
            gr = r.grammar
            Q, beta = L.conditional_mask_law(g, P, keep)
            # the shares: read off the conditioned rows by my chart (restricted to the survivors)
            corr = dict(c.correspondence)
            pold = L.pindex(g)
            old_of = [pold[corr[(q.rule, q.index)][0]] for q in gr.productions]
            Qn = Q[old_of]
            assert np.allclose(np.bincount(gr.prod_rule, Qn, minlength=len(gr.n)), 1.0)
            mine = O.read_off(gr, r.charge.array, Qn)
            assert r.shares.array == pytest.approx(mine, rel=1e-8)
            assert r.probabilities.array == pytest.approx(Qn, rel=1e-8)
            # derivation by derivation
            N = L.choose_N(gr, cap=1500, nmax=9)
            new_ds = L.derivations(gr, N)
            pnew = L.pindex(gr)

            def to_old(d):
                key = corr[(d[0], d[1])][0]
                return (key[0], key[1], tuple(to_old(x) for x in d[2]))

            images = {to_old(d) for d in new_ds}
            assert len(images) == len(new_ds)
            kept_keys = {(g.productions[k].rule, g.productions[k].index) for k in keep}

            def only_kept(d):
                return (d[0], d[1]) in kept_keys and all(only_kept(x) for x in d[2])

            old_ds = {d for d in L.derivations(g, N) if only_kept(d)}
            assert images == old_ds, "the derivations of the mask are not the kept derivations of the base"
            b_s = beta[g.start_index]
            Pn = r.probabilities.array
            for d in new_ds:
                assert L.prob(d, Pn, pnew) == pytest.approx(L.prob(to_old(d), P, pold) / b_s, rel=1e-8)
            tested += 1
        if tested == 0:
            pytest.skip("no admissible mask on this shape")


@pytest.mark.parametrize("make", BATTERY, ids=[f.__name__ for f in BATTERY])
@pytest.mark.parametrize("policy", ["keep", "law", "equal", "given"])
def test_unmask_restores_the_original(make, policy):
    """G59: UNMASK restores the masked productions and the rules the mask orphaned, from the record; the
    original skeleton comes back and, at KEEP, the original shares and pricing (VII.37(a),
    `PricedGrammars.Book.ChapterVII.unmask_maskSub_keep_pricing`, `PricedGrammars.Book.ChapterVII.maskOrphan_keep_pricing`);
    at equal shares the pricing exactly (VII.13(a), `PricedGrammars.Book.ChapterVII.unmask_maskSub_pricing_rebased`)."""
    for equal in (False, True):
        p = inst(make, 7, equal=equal, spread=1.3)
        g = p.grammar
        tested = 0
        for keys in mask_candidates(g, 7, 4):
            if L.gate_after_mask(g, set(keys)) is None:
                continue
            pol = {"keep": None, "law": Law(), "equal": Equal(), "given": None}[policy]
            if policy == "given":
                kk = L.gate_after_mask(g, set(keys))
                gm = L.masked_grammar(g, kk)
                rng = np.random.default_rng(5)
                pol = Given(O.random_shares(gm, rng))
            c = p.mask(keys, shares=pol) if pol is not None else p.mask(keys)
            u = c.undo()
            if policy == "keep" or (equal and policy == "equal"):
                L.same_priced(p, u.priced)
            else:  # the mask altered the survivors' proportions: the skeleton and charge return, not the shares
                iso = L.isomorphism(p.grammar, u.priced.grammar)
                assert iso is not None
                assert sorted(p.charge.array) == pytest.approx(sorted(u.priced.charge.array), rel=1e-12)
            tested += 1
        if tested == 0:
            pytest.skip("no admissible mask")


def test_witness_count_kept_overreports_numbers():
    """G9's own statement on a hand case: S -> a S | b at equal shares, mask nothing at S but a rule with a masked
    production: on `S -> T | U`, `T -> t1 | t2`, `U -> u` masking T's second production, the production-count-kept
    charge of S exceeds the exact expected charge (S reaches the altered T), while U (reaches none) is exact."""
    g = scfg.Grammar.from_text('S -> T | U\nT -> "t1" | "t2"\nU -> "u"')
    p = g.price()
    gamma = p.charge.array
    keys = [("T", 1)]
    keep = [k for k in range(len(g.productions)) if (g.productions[k].rule, g.productions[k].index) not in set(keys)]
    gbar, P, mask = count_kept_oracle(g, keep, gamma)
    gbar_Q = O.expected_charge_of_law(g, gamma, P)
    S, T, U = (g.rules.index(x) for x in "STU")
    assert gbar[S] > gbar_Q[S] + 1e-9 and gbar[T] > gbar_Q[T] + 1e-9
    assert gbar[U] == pytest.approx(gbar_Q[U], rel=1e-12)
    r = p.mask(keys).priced
    El = O.expected_charge_of_law(r.grammar, r.charge.array, r.probabilities.array)
    assert r.solved_charge.array == pytest.approx(El, rel=1e-10)
    assert r.solved_charge.array[0] < gbar[S]
