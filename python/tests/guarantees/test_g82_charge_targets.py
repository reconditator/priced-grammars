"""G82 - solved-charge targets: a per-rule interval check, no solve; the attainable share vectors are slices.

Guarantee G82 (quoted):

    "Solved-charge targets: a target of solved charges is attainable exactly when, at every rule, it
    lies strictly between the least and the largest production charge at the target (or
    equals their common value); the attainable share vectors are the slices of the share simplices by the target's
    hyperplanes, a per-rule interval check with no solve, and every member prices safely."

(VI.29: γ_{Γ̄^tgt}(p) = gamma(p) + sum_S c_p(S) Γ̄^tgt(S); m is in the set iff sum_{p in R} m_p / γ_{Γ̄^tgt}(p) = n_R / Γ̄^tgt(R) at every
rule; the member closest to a base is VI.31(f)'s.)

Checked, with my own γ_{Γ̄^tgt} and my own solver, on every battery shape at random charges:
  * the check: for targets that are the solved charges of a random pricing (attainable by construction) and for
    perturbed targets (each rule's Γ̄^tgt scaled by exp(N(0, 0.6)), some of them failing), `attainable`, `failing`, and every
    slice's `through` (= γ_{Γ̄^tgt}(p)), `low`, `high` equal mine; a rule is attainable exactly when Γ̄^tgt(R) is strictly between
    min and max of γ_{Γ̄^tgt}, or all γ_{Γ̄^tgt} agree (to 1e-9) and Γ̄^tgt equals them (a single production forces Γ̄^tgt(R) = γ_{Γ̄^tgt}(p));
  * every member, from `member()` and from `member(base)`, has solved charges Γ̄^tgt (my solver at its shares, relative
    1e-8), satisfies the fibre equation sum m_p / γ_{Γ̄^tgt}(p) = n_R / Γ̄^tgt(R), is a share vector, is safe (my solver), and is
    `contains`-ed; a share vector outside the set is not;
  * the target of a pricing's own solved charges has that pricing as a member, and `member(p)` is p (its
    divergence from p is 0);
  * CLOSEST MEMBER: the divergence KL(member(base) || base) (my formula, from derivation visits, II.28) is at most that of
    200 random members of the set built by random feasible moves inside each rule's slice, and a local optimiser started
    from random members (SLSQP over the slice) does not find a lower value;
  * unattainable targets are refused (`Refused`) from `member()`, and the message names the failing rule;
  * WITNESS: on R -> a | b with charges (1, 3) the interval is (1, 3): Γ̄^tgt = 2 is attained exactly at m = (1/2, 3/2) and
    Γ̄^tgt = 3 and Γ̄^tgt = 1 are not;
  * a target of expected sizes is the case of the unit charge (`UnitCharge`): the member's solved charge at unit
    charge is the target.
"""

import re

import l3oracle as L
import numpy as np
import oracle as O
import pytest
from scipy.optimize import minimize

import scfg


def targets_dict(g, gbar_tgt):
    return {name: float(gbar_tgt[i]) for i, name in enumerate(g.rules)}


def own_slices(g, gamma, gbar_tgt):
    gamma_tgt = O.through_of(g, gamma, gbar_tgt)
    out = []
    for r, ix in enumerate(L.rows_of(g)):
        lo, hi = gamma_tgt[ix].min(), gamma_tgt[ix].max()
        if len(ix) == 1 or (hi - lo) <= 1e-9 * hi:
            ok = abs(gbar_tgt[r] - gamma_tgt[ix[0]]) <= 1e-9 * gbar_tgt[r]
        else:
            ok = lo < gbar_tgt[r] < hi
        out.append((lo, hi, ok, gamma_tgt[ix]))
    return out


def fibre_ok(g, gamma, gbar_tgt, m, tol=1e-8):
    gamma_tgt = O.through_of(g, gamma, gbar_tgt)
    s = np.bincount(g.prod_rule, m / gamma_tgt, minlength=len(g.n))
    return np.max(np.abs(s - g.n / gbar_tgt) / (g.n / gbar_tgt)) < tol


@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("perturb", [False, True])
def test_interval_check_matches_mine(grammar, seed, perturb):
    g = grammar
    p, gamma, m = L.pricing(g, seed, spread=1.0)
    gbar_tgt = p.solved_charge.array.copy()
    if perturb:
        rng = np.random.default_rng(seed + 100)
        gbar_tgt = gbar_tgt * np.exp(rng.normal(0, 0.6, len(gbar_tgt)))
    t = scfg.solved_charge_targets(g, targets_dict(g, gbar_tgt), charge=gamma)
    mine = own_slices(g, gamma, gbar_tgt)
    assert t.attainable == all(ok for _, _, ok, _ in mine)
    assert set(t.failing) == {g.rules[r] for r, (_, _, ok, _) in enumerate(mine) if not ok}
    for r, sl in enumerate(t.slices):
        lo, hi, ok, gamma_tgt = mine[r]
        assert sl.rule == g.rules[r] and sl.attainable == ok
        assert np.allclose(sl.through, gamma_tgt, rtol=1e-10)
        assert sl.low == pytest.approx(lo, rel=1e-10) and sl.high == pytest.approx(hi, rel=1e-10)
    t2 = scfg.solved_charge_targets(g, gbar_tgt, charge=gamma)  # the array form
    assert t2.attainable == t.attainable
    if not perturb:
        assert t.attainable and t.contains(m)


def _null_dirs(gamma_tgt, n, gbar_tgt):
    A = np.vstack([np.ones_like(gamma_tgt), 1.0 / gamma_tgt])
    u, s, vt = np.linalg.svd(A)
    return vt[2:]  # basis of the null space of the two row constraints


def random_member_shares(g, gamma, gbar_tgt, m_lib, rng):
    """A random point of the slice: a random feasible move from the library's member inside every rule."""
    gamma_tgt = O.through_of(g, gamma, gbar_tgt)
    out = m_lib.copy()
    for ix in L.rows_of(g):
        Z = _null_dirs(gamma_tgt[ix], g.n[g.prod_rule[ix[0]]], gbar_tgt[g.prod_rule[ix[0]]])
        if len(Z) == 0:
            continue
        d = rng.normal(size=len(Z)) @ Z
        x0 = m_lib[ix]
        # largest step keeping every share >= 5 % of its start, both directions
        neg = np.where(d < 0, -(0.95 * x0) / np.minimum(d, -1e-300), np.inf).min()
        pos = np.where(d > 0, (0.95 * x0) / np.maximum(d, 1e-300), np.inf).min()
        t = rng.uniform(-pos, neg) if np.isfinite(pos) and np.isfinite(neg) else 0.0
        out[ix] = x0 + t * d
    return out


def kl_priced(g, gamma, m, base_P):
    gbar = L.robust_solve(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    return L.kl(g, P, base_P)


@pytest.mark.parametrize("seed", range(3))
def test_every_member_prices_to_the_target_and_is_safe(request, grammar, seed):
    g = grammar
    p, gamma, m = L.pricing(g, seed + 3, spread=1.0)
    gbar_tgt = p.solved_charge.array
    t = scfg.solved_charge_targets(g, gbar_tgt, charge=gamma)
    base, _, mb = L.pricing(g, seed + 40, spread=1.5)
    base = g.price(charge=gamma, shares=mb)
    for mem in (t.member(), t.member(base).priced, t.member(p).priced):
        ms = mem.shares.array
        assert L.is_share_vector(g, ms)
        assert fibre_ok(g, gamma, gbar_tgt, ms)
        gbar = L.robust_solve(g, gamma, ms)
        assert np.allclose(gbar, gbar_tgt, rtol=1e-8)
        assert np.allclose(mem.solved_charge.array, gbar_tgt, rtol=1e-8)
        assert L.own_rho_of_priced(mem)[0] < 1.0
        assert t.contains(ms)
    assert np.allclose(t.member(p).priced.shares.array, m, rtol=1e-6)  # p is a member and is its own closest
    assert abs(t.member(p).divergence) < 1e-9
    rng = np.random.default_rng(seed)
    other = O.random_shares(g, rng, 1.0)
    if not fibre_ok(g, gamma, gbar_tgt, other, tol=1e-6):
        assert not t.contains(other)


@pytest.mark.parametrize("seed", range(2))
def test_member_closest_to_a_base_is_least_divergent(grammar, seed):
    g = grammar
    if not any(len(ix) >= 3 for ix in L.rows_of(g)):
        pytest.skip("every rule has at most two productions: the slice is a single point")
    p, gamma, m = L.pricing(g, seed + 8, spread=1.0)
    gbar_tgt = p.solved_charge.array
    t = scfg.solved_charge_targets(g, gbar_tgt, charge=gamma)
    _, _, mb = L.pricing(g, seed + 90, spread=1.5)
    base = g.price(charge=gamma, shares=mb)
    base_P = base.probabilities.array
    mem = t.member(base)
    m_lib = mem.priced.shares.array
    d_lib = kl_priced(g, gamma, m_lib, base_P)
    assert d_lib == pytest.approx(mem.divergence, rel=1e-6, abs=1e-9)
    rng = np.random.default_rng(seed)
    for _ in range(200):
        mr = random_member_shares(g, gamma, gbar_tgt, m_lib, rng)
        assert fibre_ok(g, gamma, gbar_tgt, mr, 1e-7)
        assert kl_priced(g, gamma, mr, base_P) >= d_lib - 1e-9


@pytest.mark.parametrize("name", ["expression", "mutual", "ternary"])

def test_local_optimiser_does_not_beat_the_closest_member(name):
    import grammars as GR

    g = getattr(GR, name)()
    p, gamma, m = L.pricing(g, 5)
    gbar_tgt = p.solved_charge.array
    t = scfg.solved_charge_targets(g, gbar_tgt, charge=gamma)
    base = g.price(charge=gamma, shares=L.pricing(g, 77, spread=1.5)[2])
    base_P = base.probabilities.array
    m_lib = t.member(base).priced.shares.array
    d_lib = kl_priced(g, gamma, m_lib, base_P)
    gamma_tgt = O.through_of(g, gamma, gbar_tgt)
    blocks = [(ix, _null_dirs(gamma_tgt[ix], 0, 0)) for ix in L.rows_of(g)]
    free = [(ix, Z) for ix, Z in blocks if len(Z)]
    sizes = [len(Z) for _, Z in free]

    def build(y):
        mm, k = m_lib.copy(), 0
        for (ix, Z), s in zip(free, sizes):
            mm[ix] = m_lib[ix] + y[k:k + s] @ Z
            k += s
        return mm

    cons = [{"type": "ineq", "fun": lambda y: build(y) - 1e-6}]
    rng = np.random.default_rng(0)
    for _ in range(4):
        y0 = rng.normal(0, 0.05, sum(sizes))
        if np.any(build(y0) <= 1e-6):
            y0 = np.zeros_like(y0)
        res = minimize(lambda y: kl_priced(g, gamma, build(y), base_P), y0, constraints=cons, method="SLSQP",
                       options={"maxiter": 200, "ftol": 1e-12})
        if np.all(build(res.x) > 0):
            assert res.fun >= d_lib - 1e-7, (res.fun, d_lib)


@pytest.mark.parametrize("seed", range(3))
def test_unattainable_targets_are_refused_naming_the_rule(grammar, seed):
    g = grammar
    p, gamma, m = L.pricing(g, seed + 12)
    gbar_tgt = p.solved_charge.array.copy()
    rng = np.random.default_rng(seed)
    r = int(rng.integers(len(g.n)))
    gbar_tgt[r] *= 1e4  # far above every γ_{Γ̄^tgt} at this rule (its productions carry at most gamma + sum c Γ̄^tgt(S) ... unless self-referencing)
    t = scfg.solved_charge_targets(g, gbar_tgt, charge=gamma)
    mine = own_slices(g, gamma, gbar_tgt)
    if all(ok for *_, ok, _ in mine):
        pytest.skip("this perturbation stayed attainable")
    assert not t.attainable
    with pytest.raises(scfg.Refused) as ei:
        t.member()
    named = re.findall(r"rule '([^']+)'", str(ei.value))
    assert named and all(not mine[g.rule_index(x)][2] for x in named)


def test_witness_two_productions():
    g = scfg.Grammar.from_text('R -> "a" | "b" [cost=2]')  # step charges (1, 3)
    t = scfg.solved_charge_targets(g, {"R": 2.0})
    assert t.attainable and t.slices[0].low == 1.0 and t.slices[0].high == 3.0
    assert t.member().shares.array == pytest.approx([0.5, 1.5])
    assert t.contains({"R": [0.5, 1.5]}) and not t.contains({"R": [1.0, 1.0]})
    for gbar_tgt in (3.0, 1.0, 4.0, 0.5):
        tt = scfg.solved_charge_targets(g, {"R": gbar_tgt})
        assert not tt.attainable and tt.failing == ("R",)
        with pytest.raises(scfg.Refused):
            tt.member()


def test_equal_shares_are_a_member_only_at_their_own_expected_charges():
    g = scfg.Grammar.from_text('E -> E "+" T | T\nT -> "(" E ")" | "x" [cost=2] | "y"')
    eq = g.price()
    t_eq = scfg.solved_charge_targets(g, eq.solved_charge.array)
    assert t_eq.contains(np.ones(len(g.productions)))
    other = scfg.solved_charge_targets(g, eq.solved_charge.array * np.array([1.0, 1.1]))
    assert other.attainable and not other.contains(np.ones(len(g.productions)))


def test_expected_size_is_the_unit_charge_case():
    g = scfg.Grammar.from_text('S -> S S | "a" | "b" | "c"')
    t = scfg.solved_charge_targets(g, {"S": 7.0}, charge=scfg.UnitCharge())
    assert t.attainable
    q = t.member()
    assert q.solved_charge.array[0] == pytest.approx(7.0, rel=1e-8)
    assert q.expected_size() == pytest.approx(7.0, rel=1e-8)
    assert L.own_rho_of_priced(q)[0] < 1.0
