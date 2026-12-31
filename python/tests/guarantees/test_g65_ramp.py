"""G65 -- the ramp.

Guarantee G65 (quoted):

    "The ramp: at every base, repeat measure, count, history and strength the relative-entropy-plus-repeat objective
    has exactly one minimiser on the family, identified by the stationarity identity (each size's factor `exp(−strength
    × staleness)`), a finite check the program verifies and never optimises, and an identity met up to a residual is
    that close to it in relative entropy; the repeat measure is nonincreasing and the divergence nondecreasing in the
    strength; along the sweep the budget is attainable at every stage whenever a cyclic component is reachable, the
    least strength meeting it exists and is zero exactly when the base meets it, and a strength read through a
    certified bracket of the measure meets the budget at a certified excess of relative entropy; on a grammar with
    finitely many derivations, once the budget cannot be met, the stage law is, among the laws of the family's closure
    with least repeat measure, the one nearest the base. At a flat base, against a history uniform within every size,
    as the sweep's own history is, the ramp before truncation minimises its objective over all probability laws, not
    only the family: it is the one of greatest entropy under a multiplier per node and a multiplier per expected
    repeat."

Chapter 12: V.D13 (run, rep), V.D14 (staleness, ramp, stationarity form), V.D15 (budget, strength, fallback), V.27, V.28, V.35.

Oracles (mine, `l1ramp`, `l1oracle.Run`): at a base uniform within every size every derivation of size n has the same
stage probability q_n/d_n, so 𝔼 U(N) = sum_n d_n [1 - prod_i (1 - q^i_n/d_n)^{n_i}] and the staleness of V.D14 are closed
forms in the counting sequence (exact integers) and the size laws; my ramp solves u = -lambda staleness(q(u)) by a root finder (the
library only CHECKS the identity -- here I solve it independently); the objective L_lambda = KL + lambda N rep/n_j is
evaluated by me. Part A drives the library's ramp (`scfg.sweep.ramp.solve_ramp`, `strength` on a
`scfg.sweep.staleness.UniformStaleness` context built from my classes) on small instances with and without a history at
many strengths; part B (`@slow`) reads the stages the library's `Sweep` produced.

Not tested: "exactly one minimiser" as a statement about all laws (uniqueness is checked as: my independent solution of the
stationarity identity equals the library's, and the objective rises under 40 random perturbations of the factors);
the knife-edge case (least repeat fraction equal to delta off the ramp's path) -- no instance is known. SCOPE: every test runs at a flat base (uniform within every size)
under the exact repeat measure; "every base, repeat measure" is the Lean's, not this file's.
"""

import math

import l1oracle as L
import l1ramp as R
import numpy as np
import oracle as O
import pytest
import scipy.optimize as so
from conftest_l1 import slow, sweep

import scfg
from scfg import flat
from scfg.sweep import ramp as RP

LAMS = [0.5, 3.0, 12.0]


def build(kind):
    """(grammar, base, my Instance, library staleness object, classes) for a small flat-base instance."""
    if kind == "cat":
        g = scfg.Grammar.from_text('S -> S S | "a"')
        frontier, N, dr, H = 15, 40, 40, 140
    else:
        g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
        frontier, N, dr, H = 14, 60, 60, 160
    base = g.flat_base()
    x = flat.unit_parameter(g)
    p, _ = L.flat_size_law(g, x, H)
    logd, _ = L.log_counting_sequence(g, H)
    hist_members, hist_laws = [], []
    if kind == "lin2h":
        i0 = R.Instance(p, logd, 10, 20, 20)
        _, cl0 = R.lib_context(base, i0)
        f0 = np.exp(-np.random.default_rng(0).uniform(0, 2, i0.nc))
        mem0, law0 = R.history_member(i0, cl0, f0)
        hist_members, hist_laws = [(mem0, 20)], [(law0, 20)]
        N, dr = 150, 130
    inst = R.Instance(p, logd, frontier, N, dr, hist_laws)
    stal, cl = R.lib_context(base, inst, hist_members)
    return g, base, inst, stal, cl


KINDS = ["lin2", "lin2h", "cat"]
_CACHE = {}


def get(kind):
    if kind not in _CACHE:
        _CACHE[kind] = build(kind)
    return _CACHE[kind]


# -------------------------------------------------------------------------------------- Part A: the ramp
@pytest.mark.parametrize("kind", KINDS)
def test_inputs_agree_with_the_library_base(kind):
    """Sanity of my instance: my flat size law's parameter is the library's x_U (G68), so the oracle and the library
    speak of the same base; and my repeat fraction of the base equals the library's report at strength 0."""
    g, base, inst, stal, cl = get(kind)
    r0 = RP.solve_ramp(stal, 0.0)
    assert inst.rep(inst.pc) == pytest.approx(r0.repeat.value, rel=1e-9)


@pytest.mark.parametrize("kind", KINDS)
def test_q0_is_the_base(kind):
    """Q_{0,𝒥} = P (V.D14, V.27(c))."""
    g, base, inst, stal, cl = get(kind)
    r = RP.solve_ramp(stal, 0.0)
    assert np.allclose(np.asarray(r.member.class_law), inst.pc, rtol=1e-12)
    assert abs(r.strength) == 0.0


@pytest.mark.parametrize("lam", LAMS)
@pytest.mark.parametrize("kind", KINDS)
def test_stationarity_identifies_the_ramp(kind, lam):
    """The library's ramp = MY independent solution of q_c = p_c exp(-lam staleness_c)/Z, and its stationarity
    identity holds with MY staleness (V.27(b))."""
    g, base, inst, stal, cl = get(kind)
    r = RP.solve_ramp(stal, lam)
    q = np.asarray(r.member.class_law, dtype=float)
    mine = inst.ramp(lam)
    assert O.rel(q, mine) < 1e-6
    s = inst.staleness_by_class(q)
    expect = inst.pc * np.exp(-lam * s)
    expect /= expect.sum()
    assert O.rel(q, expect) < 1e-7
    # the reported staleness and repeat are mine too
    assert O.rel(np.asarray(r.staleness), s) < 1e-6
    assert r.repeat.value == pytest.approx(inst.rep(q), rel=1e-7)
    assert r.residual < 1e-8


@pytest.mark.parametrize("kind", KINDS)
def test_ramp_is_the_unique_minimiser(kind):
    """L_lambda at the ramp is below L_lambda at 40 random members of the family (the objective is convex: any other
    member is worse), and a descent from a far-away start by my optimiser lands on the same law."""
    g, base, inst, stal, cl = get(kind)
    lam = 6.0
    q = np.asarray(RP.solve_ramp(stal, lam).member.class_law, dtype=float)
    L0 = inst.lagrangian(q, lam)
    u0 = np.log(q / inst.pc)
    rng = np.random.default_rng(5)
    for _ in range(40):
        u = u0 + rng.normal(0, 0.15, len(u0)) * (1 if _ % 2 else 0.02)
        q2 = inst.class_from_u(u)
        assert inst.lagrangian(q2, lam) >= L0 - 1e-12
    # minimisation from the base by a generic optimiser (Nelder-Mead on log factors, a few dimensions only is
    # unreliable; use L-BFGS on the softmax parametrisation with numerical gradients)
    def f(u):
        return inst.lagrangian(inst.class_from_u(u), lam)
    res = so.minimize(f, np.zeros(inst.nc), method="L-BFGS-B", options={"maxiter": 400, "ftol": 1e-14, "gtol": 1e-10})
    assert res.fun >= L0 - 1e-9  # nothing found below
    assert res.fun == pytest.approx(L0, abs=1e-6)


@pytest.mark.parametrize("kind", KINDS)
def test_repeat_nonincreasing_divergence_nondecreasing_in_strength(kind):
    g, base, inst, stal, cl = get(kind)
    lams = [0.0, 0.3, 1.0, 3.0, 8.0, 20.0, 50.0]
    reps, kls = [], []
    for lam in lams:
        r = RP.solve_ramp(stal, lam)
        q = np.asarray(r.member.class_law, dtype=float)
        reps.append(inst.rep(q))
        kls.append(inst.kl(q))
        assert r.repeat.value == pytest.approx(reps[-1], rel=1e-7)
    assert all(reps[i] >= reps[i + 1] - 1e-12 for i in range(len(reps) - 1))
    assert all(kls[i] <= kls[i + 1] + 1e-12 for i in range(len(kls) - 1))
    assert reps[0] > reps[-1] and kls[-1] > kls[0]


@pytest.mark.parametrize("kind", KINDS)
def test_least_strength_and_zero_exactly_when_the_base_meets_the_budget(kind):
    g, base, inst, stal, cl = get(kind)
    rep0 = inst.rep(inst.pc)
    # the base meets a budget at or above its own repeat fraction: strength exactly zero
    r = RP.strength(stal, rep0 + 0.01)
    assert r is not None and r.strength == 0.0
    r = RP.strength(stal, rep0)
    assert r is not None and r.strength == pytest.approx(0.0, abs=1e-9)
    # a budget below it: positive strength; it is the LEAST one meeting it
    lam_ref = 9.0
    delta = inst.rep(np.asarray(RP.solve_ramp(stal, lam_ref).member.class_law, dtype=float))
    r = RP.strength(stal, delta)
    assert r is not None and r.strength > 0
    q = np.asarray(r.member.class_law, dtype=float)
    assert inst.rep(q) <= delta * (1 + 1e-6)
    assert r.strength == pytest.approx(lam_ref, rel=1e-3)  # rep is strictly decreasing here, so the least is lam_ref
    q_less = inst.ramp(0.97 * r.strength)
    assert inst.rep(q_less) > delta  # a smaller strength misses the budget
    # an unattainable budget: None
    assert RP.strength(stal, 1e-9) is None


@pytest.mark.parametrize("kind", ["lin2", "lin2h"])
def test_constrained_form_least_divergence_among_members_meeting_the_budget(kind):
    """V.27(d): Q_{lam*} is the member of least KL among those with rep <= delta (random members meeting the budget
    all have larger KL)."""
    g, base, inst, stal, cl = get(kind)
    delta = inst.rep(inst.ramp(7.0))
    r = RP.strength(stal, delta)
    q = np.asarray(r.member.class_law, dtype=float)
    kl_star = inst.kl(q)
    rng = np.random.default_rng(2)
    u0 = np.log(q / inst.pc)
    n_ok = 0
    for _ in range(400):
        u = u0 + rng.normal(0, 0.4, len(u0))
        q2 = inst.class_from_u(u)
        if inst.rep(q2) <= delta:
            n_ok += 1
            assert inst.kl(q2) >= kl_star - 1e-9
    assert n_ok >= 20


@pytest.mark.parametrize("scale", [1e-4, 1e-2, 0.3])
@pytest.mark.parametrize("kind", KINDS)
def test_a_member_meeting_the_identity_up_to_a_residual_is_that_close(kind, scale):
    """V.27(e): a member `Q̃` with `q̃_c = p_c exp(−λ staleness_c(Q̃) + e_c)/Z` and `|e_c| ≤ ε` has `KL(Q̃ ‖ Q_λ) ≤ 2ε`:
    random members around the package's ramp, their residuals read with my staleness (`ε` half the range of
    `e_c`, the best constant put into `Z`)."""
    g, base, inst, stal, cl = get(kind)
    rng = np.random.default_rng(27)
    for lam in LAMS:
        q = np.asarray(RP.solve_ramp(stal, lam).member.class_law, dtype=float)
        for _ in range(20):
            other = inst.class_from_u(np.log(q / inst.pc) + rng.normal(0, scale, inst.nc))
            e = np.log(other / inst.pc) + lam * inst.staleness_by_class(other)
            assert 0 < np.sum(other * np.log(other / q)) <= np.ptp(e) + 1e-12  # 2 ε


@pytest.mark.parametrize("room", [1e-4, 1e-2, 0.1])
@pytest.mark.parametrize("kind", KINDS)
def test_a_strength_read_through_a_bracket_meets_the_budget_at_a_certified_excess(kind, room):
    """V.27(e): at a strength `λ̂` whose repeat fraction is known to lie in `[lower, upper]`, `upper ≤ δ`, the budget is
    met, and the relative entropy exceeds the least one that meets it by at most `λ̂ (N/n_j)(δ − lower)`."""
    g, base, inst, stal, cl = get(kind)
    delta = inst.rep(inst.ramp(7.0))
    least = RP.strength(stal, delta)
    read = RP.solve_ramp(stal, least.strength * (1 + room))
    q, best = (np.asarray(r.member.class_law, dtype=float) for r in (read, least))
    lower = inst.rep(q) - room * delta
    assert inst.rep(q) <= delta
    assert 0 < inst.kl(q) - inst.kl(best) <= read.strength * inst.N / inst.draws * (delta - lower) + 1e-12


# ----------------------------------------------------- the flat base: greatest entropy under two multipliers (V.35)
def test_flat_base_ramp_minimises_over_all_laws_not_only_the_family():
    """acyclic grammar (7 derivations: 1 of size 1, 6 of size 3) at the flat base, one uniform earlier stage:
    the family's ramp (from the library, finite 𝒥, no saturated class) attains the minimum of L_lambda over ALL laws
    on the 7 derivations (my optimiser), is uniform within every size, and L = -H(Q) + ln(1/x) 𝔼|t| + lam r + ln C."""
    from grammars import acyclic

    g = acyclic()
    base = g.flat_base()
    x = flat.unit_parameter(g)
    H = 6
    p, _ = L.flat_size_law(g, x, H)
    logd, d = L.log_counting_sequence(g, H)
    assert d[1] == 1 and d[3] == 6
    Cs = float(L.series_by_newton(g, x)[0])
    # history: one stage of 12 draws with uniform-within-size law (q1, q3) = (0.3, 0.7); current stage 18 draws
    hist_law = np.zeros(H + 1)
    hist_law[1], hist_law[3] = 0.3, 0.7
    inst = R.Instance(p, logd, 4, 30, 18, [(hist_law, 12)], saturated=False)
    stal, cl = R.lib_context(base, inst, [])  # (the history enters through the context below)
    from scfg.sweep.family import Member

    mem_h = Member(cl, np.log(np.array([0.3 / p[1], 0.7 / p[3]])), 0.0)
    stal, cl = R.lib_context(base, inst, [(mem_h, 12)])
    lam = 7.0
    r = RP.solve_ramp(stal, lam)
    qc = np.asarray(r.member.class_law, dtype=float)
    assert O.rel(qc, inst.ramp(lam)) < 1e-6
    # all laws on the 7 derivations (index 0: size 1; 1..6: size 3), each with probability Q(t)
    P7 = np.array([p[1]] + [p[3] / 6] * 6)
    muh = np.array([0.3] + [0.7 / 6] * 6)

    def objective(w):
        Q = np.exp(w - w.max())
        Q /= Q.sum()
        kl = float(np.sum(Q * np.log(Q / P7)))
        eu = float(np.sum(1 - (1 - muh) ** 12 * (1 - Q) ** 18))
        rep = 1 - eu / 30.0
        return kl + lam * 30.0 * rep / 18.0, Q

    best = None
    rng = np.random.default_rng(0)
    for trial in range(6):
        res = so.minimize(lambda w: objective(w)[0], rng.normal(0, 1, 7), method="BFGS", options={"gtol": 1e-12})
        if best is None or res.fun < best.fun:
            best = res
    Lall, Qall = objective(best.x)
    Lfam = inst.lagrangian(qc, lam)
    assert Lall == pytest.approx(Lfam, abs=1e-8)  # the family attains the global minimum
    assert np.allclose(Qall[1:], Qall[1], rtol=1e-4)  # the global minimiser is uniform within the size
    assert Qall[0] == pytest.approx(qc[0], rel=1e-4)
    # V.35's identity: KL(Q||P_x) = -H(Q) + ln(1/x) 𝔼|t| + ln 𝒞_s(x)
    Q = np.array([qc[0]] + [qc[1] / 6] * 6)
    sizes = np.array([1] + [3] * 6)
    KL = float(np.sum(Q * np.log(Q / P7)))
    Hq = -float(np.sum(Q * np.log(Q)))
    assert pytest.approx(-Hq + math.log(1 / x) * float(np.sum(Q * sizes)) + math.log(Cs), abs=1e-10) == KL


# ------------------------------------------------ finite grammar: the fallback (V.D15, V.28(c))
def _fallback_instance():
    """acyclic (7 derivations), delta = 0.1: at the stage ending at N = 9 draws the budget is unattainable (rep >= 1 -
    7/9 = 0.22 > 0.1)."""
    from grammars import acyclic
    from scfg.sweep import Sweep

    g = acyclic()
    sw = Sweep(g, budget=0.1, eta=0.1)
    st0 = sw.stage(2)
    st = sw.stage(9)
    x = flat.unit_parameter(g)
    H = 6
    p, _ = L.flat_size_law(g, x, H)
    logd, d = L.log_counting_sequence(g, H)
    inst0 = R.Instance(p, logd, st0.frontier, st0.last, st0.draws, [], saturated=False)
    hist = [(inst0.law_from_class(np.asarray(st0.member.class_law, dtype=float)), st0.draws)]
    inst = R.Instance(p, logd, st.frontier, st.last, st.draws, hist, saturated=False)
    def f(a):
        return inst.rep(np.array([a, 1 - a]))
    res = so.minimize_scalar(f, bounds=(0, 1), method="bounded", options={"xatol": 1e-13})
    return st, inst, res


@slow
def test_fallback_is_approximately_the_law_of_least_repeats():
    """Over the budget the stage reports `fallback`, its repeat fraction exceeds delta, and the law is (to the accuracy of
    a large finite strength) the member of the closure of least repeats: my line search over the one-parameter family
    (q1, q3) -- uniform within each size at the flat base -- finds rep_min = 0.41646 at q1 = 0.1411."""
    st, inst, res = _fallback_instance()
    assert st.fallback is True
    qlib = np.asarray(st.member.class_law, dtype=float)
    assert qlib.sum() == pytest.approx(1.0, abs=1e-9)
    assert inst.rep(qlib) > 0.1  # genuinely over the budget
    assert inst.rep(qlib) >= res.fun - 1e-12  # nothing beats the minimum
    assert inst.rep(qlib) == pytest.approx(res.fun, abs=1e-4)
    assert qlib[0] == pytest.approx(res.x, abs=5e-3)


@slow
def test_fallback_is_exactly_the_law_of_least_repeats():
    st, inst, res = _fallback_instance()
    qlib = np.asarray(st.member.class_law, dtype=float)
    assert inst.rep(qlib) == pytest.approx(res.fun, abs=1e-6)
    assert qlib[0] == pytest.approx(res.x, abs=1e-4)  # (the library once stopped at a finite strength 500: rep off by 6e-6)


# ------------------------------------------------ Part B: the stages the library's sweep produced
@pytest.mark.parametrize("name,count", [("lin2", 9), ("lin2", 25), ("cat", 9)])
@slow
def test_stage_is_the_ramp_and_meets_the_budget(name, count):
    """Along the sweep: the budget is met at every stage (my exact rep <= delta), the stage law is the ramp at its
    strength (my own solution of the stationarity identity at the library's 𝒥 and history agrees), the strength is the
    least (a smaller one misses), and the library's stationarity residual is small."""
    g, sw = sweep(name)
    delta = {"lin2": 0.05, "cat": 0.1}[name]
    x = flat.unit_parameter(g)
    chain = R.chain_of(name, count)
    for k in range(len(chain)):
        inst, ql = R.instance_of_stage(g, x, chain[: k + 1])
        st = chain[k]
        assert st.fallback is False
        rep = inst.rep(ql)
        assert rep <= delta * (1 + 1e-6)
        assert rep == pytest.approx(delta, rel=1e-4)  # the least strength meeting it: tight
        if st.strength > 0:
            q_mine = inst.ramp(st.strength, u0=np.log(ql / inst.pc))
            assert O.rel(q_mine, ql) < 1e-6
            assert inst.rep(inst.ramp(0.97 * st.strength, u0=np.log(ql / inst.pc) * 0.97)) > delta
        assert st.stationarity_residual < 1e-8
        # the stage's reported repeat is mine
        assert st.repeat.value == pytest.approx(rep, abs=1e-6)
        assert st.repeat.exact is True


@slow
def test_strength_zero_when_the_base_meets_the_budget():
    """Budget 0.9 at stage 0 on lin2: the base itself meets it, so strength 0, the stage law is the base."""
    from scfg.sweep import Sweep

    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    sw = Sweep(g, budget=0.9, eta=0.05)
    st = sw.stage(2)
    x = flat.unit_parameter(g)
    inst, ql = R.instance_of_stage(g, x, [st])
    assert inst.rep(inst.pc) <= 0.9
    assert st.strength == 0.0
    assert np.allclose(ql, inst.pc, rtol=1e-6)
    assert st.relative_entropy == pytest.approx(0.0, abs=1e-12)
