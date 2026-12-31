"""G47 - tuning in share coordinates: gradients of the solved charge through the adjoint of the solver Jacobian.

Guarantee G47 (quoted):

    "Tuning in share coordinates: gradients of the solved charge with respect to shares run through the
    adjoint of the solver Jacobian; the Fisher metric is block-diagonal over rules in the pricing-output coordinates
    (pulled back to shares it can couple rules: a stated witness); a second-order step in share softmax coordinates
    keeps every iterate safe; the same gradients and metric hold in emphasis coordinates on the charge, whose kernel
    is the tangent space, one dimension for each reachable rule, of the cone of charges pricing the law; without full
    column rank the second-order step converges locally to a point of the solution fibre whenever the rank is constant
    there (VI.28; a sufficient condition: every rule with several productions carries one charge and one multiset of
    references on all of them, or has two productions with distinct solved charges through them)."

(VI.19-VI.22, VI.27, VI.28; VI.28 holds wherever J_res has constant rank near the target, and its clause (d), every
rule with n_R >= 2 carrying one charge and one multiset of references on all its productions, or having two productions
with distinct solved charges through them, is "a sufficient condition for constant rank", not the condition.) The first-order part is tested below against my own oracles; the second-order part and the emphasis coordinates
follow.

Tested, on every battery shape at random charges and shares, against my own oracles:
  * `charge_jacobian(q)` (d Γ̄(R) / d eta_p, logits eta of the shares) equals the central finite differences of Γ̄ under
    my own solver at shares sigma(eta +- h e_p); and equals the closed form of VI.19(a): the column of production p
    in rule R is (I - J)^{-1} 𝟙_R * P(p|R) (Γ̄(p) - Γ̄(R)) with J my own solver Jacobian; the per-rule column sum is
    zero (gauge);
  * `charge_gradient(q, a)` is a^T of that matrix for every accepted form of the coefficients (None = the start's Γ̄,
    a rule name, {rule: a}, an array over rules), and for the start it is u_s(R) P(p|R) (Γ̄(p) - Γ̄(R)) with the solver
    visitation u_s = (I - J^T)^{-1} 𝟙_s (one adjoint solve);
  * `wrt="shares"` equals finite differences of my solver with respect to the unconstrained share coordinates (the
    solver map extends to any positive m);
  * RANK (VI.19(c)): rank of the logit Jacobian equals the number of rules whose solved charges through the
    productions are not all equal; it has full column rank on the gauge quotient (rank = sum (n_R - 1)) exactly when
    every rule has n_R <= 2 with unequal solved charges where n_R = 2 - checked at random charges and at the
    default charges (where parallel and lexical productions have equal solved charges);
  * first-order descent in the logits: every iterate of a normalised gradient step is safe (certified by my own
    operator) and the objective falls.
The second-order part (`scfg.moves.gradient`, `scfg.moves.tune`), on every battery shape:
  * the Fisher metric (VI.20(b)) in logits is `Dχᵀ F_out Dχ` with my own visitation and my own differences of the
    rows; the witness W-VI.20(b) has a nonzero cross-rule entry;
  * the second-order step (VI.21, VI.22): Levenberg-Marquardt with Armijo search and the minimum-norm Gauss-Newton
    step toward an achievable target: the objective never increases, every iterate is certified safe by my own
    operator, and the objective falls to zero (to the fibre where the rank is deficient, VI.28);
  * emphasis coordinates (VI.27, III.23): the Jacobian of Γ̄ in the emphasis against my solver at `γ·e^h`,
    nonnegative; the kernel of the emphasis metric is `null_emphasis` of the rule vectors, rank Σ(n_R - 1).
The rates (quadratic, superlinear, 1 - α), the witnesses of VI.21, VI.23 and VI.28, the statistic gradient (VI.19(b))
and the full Hessian (VI.20(a)) are tested in `tests/test_moves_tuning.py`.
"""

import itertools

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg


def own_jres(g, gamma, m):
    """(J_res (nR x nP), Γ̄, P, Γ̄(·)) in logits by the closed form of VI.19(a)."""
    gbar = L.robust_solve(g, gamma, m)
    P, gbar_prod = O.output(g, gamma, m, gbar)
    D = L.solver_jacobian(g, gamma, m, gbar)
    inv = np.linalg.inv(np.eye(len(g.n)) - D)
    J = np.zeros((len(g.n), len(g.productions)))
    for p in range(len(g.productions)):
        R = g.prod_rule[p]
        J[:, p] = inv[:, R] * P[p] * (gbar_prod[p] - gbar[R])
    return J, gbar, P, gbar_prod


def fd_logit(g, gamma, eta, h=1e-6):
    nR, nP = len(g.n), len(g.productions)
    out = np.zeros((nR, nP))
    for p in range(nP):
        e = np.zeros(nP)
        e[p] = h
        gbar_plus = O.solve_fixed_point(g, gamma, _sig(g, eta + e))
        Wm = O.solve_fixed_point(g, gamma, _sig(g, eta - e))
        out[:, p] = (gbar_plus - Wm) / (2 * h)
    return out


def _sig(g, eta):
    out = np.empty(len(eta))
    for r, ix in enumerate(L.rows_of(g)):
        e = np.exp(eta[ix] - eta[ix].max())
        out[ix] = g.n[r] * e / e.sum()
    return out


def instance(g, seed, spread=0.8):
    p, gamma, m = L.pricing(g, seed, spread=spread, lo=0.2, hi=5.0)
    return p, gamma, m


@pytest.mark.parametrize("seed", range(3))
def test_jacobian_matches_finite_differences_and_the_closed_form(grammar, seed):
    g = grammar
    p, gamma, m = instance(g, seed)
    J = scfg.moves.charge_jacobian(p)
    assert J.shape == (len(g.n), len(g.productions))
    eta = np.log(m / g.n[g.prod_rule])
    fd = fd_logit(g, gamma, eta)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(J - fd)) < 2e-5 * scale, np.max(np.abs(J - fd))
    Jo, gbar, P, gbar_prod = own_jres(g, gamma, m)
    assert np.max(np.abs(J - Jo)) < 1e-8 * scale
    for ix in L.rows_of(g):
        assert np.allclose(J[:, ix].sum(axis=1), 0.0, atol=1e-9 * scale)  # the gauge: per-rule sum zero


@pytest.mark.parametrize("seed", range(3))
def test_gradient_is_the_adjoint_solve_for_every_form_of_coefficients(grammar, seed):
    g = grammar
    p, gamma, m = instance(g, seed + 5)
    Jo, gbar, P, gbar_prod = own_jres(g, gamma, m)
    D = L.solver_jacobian(g, gamma, m, gbar)
    # the start's gradient: u_s(R) P(p|R) (Γ̄(p) - Γ̄(R)), u_s = (I - J^T)^{-1} 𝟙_s: ONE adjoint solve
    s = g.start_index
    e = np.zeros(len(g.n))
    e[s] = 1.0
    u = np.linalg.solve((np.eye(len(g.n)) - D).T, e)
    want = u[g.prod_rule] * P * (gbar_prod - gbar[g.prod_rule])
    got = scfg.moves.charge_gradient(p)
    assert np.allclose(np.array([got[(pr.rule, pr.index)] for pr in g.productions]), want, rtol=1e-6, atol=1e-9)
    rng = np.random.default_rng(seed)
    a = rng.normal(size=len(g.n))
    want_a = a @ Jo
    for coef in (a, {name: float(a[i]) for i, name in enumerate(g.rules)}):
        gg = scfg.moves.charge_gradient(p, coef)
        assert np.allclose(np.array([gg[(pr.rule, pr.index)] for pr in g.productions]), want_a, rtol=1e-6, atol=1e-9)
    gn = scfg.moves.charge_gradient(p, g.rules[-1])
    assert np.allclose(np.array([gn[(pr.rule, pr.index)] for pr in g.productions]), Jo[len(g.n) - 1], rtol=1e-6, atol=1e-9)


@pytest.mark.parametrize("seed", range(2))
def test_gradient_in_share_coordinates(grammar, seed):
    g = grammar
    p, gamma, m = instance(g, seed + 9)
    Js = scfg.moves.charge_jacobian(p, wrt="shares")
    nR, nP = Js.shape
    fd = np.zeros((nR, nP))
    for q in range(nP):
        h = 1e-6 * m[q]
        e = np.zeros(nP)
        e[q] = h
        fd[:, q] = (O.solve_fixed_point(g, gamma, m + e) - O.solve_fixed_point(g, gamma, m - e)) / (2 * h)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(Js - fd)) < 1e-4 * scale, (np.max(np.abs(Js - fd)), scale)


def _predicted_rank(g, gbar, gbar_prod):
    n = 0
    for r, ix in enumerate(L.rows_of(g)):
        if len(ix) > 1 and (gbar_prod[ix].max() - gbar_prod[ix].min()) > 1e-9 * gbar_prod[ix].max():
            n += 1
    return n


def _rank(J):
    s = np.linalg.svd(J, compute_uv=False)
    return int(np.sum(s > 1e-9 * s.max())) if s.max() > 0 else 0


@pytest.mark.parametrize("which", ["random", "default"])
def test_rank_of_the_jacobian(grammar, which):
    g = grammar
    if which == "random":
        p, gamma, m = instance(g, 3, spread=0.8)
    else:
        p, gamma, m = g.price(), g.price().charge.array, g.price().shares.array  # equal shares at the default charge
    J = scfg.moves.charge_jacobian(p)
    Jo, gbar, P, gbar_prod = own_jres(g, gamma, m)
    assert _rank(J) == _rank(Jo)
    assert _rank(J) == _predicted_rank(g, gbar, gbar_prod)
    dim = int(sum(len(ix) - 1 for ix in L.rows_of(g)))
    equal_charges_somewhere = _predicted_rank(g, gbar, gbar_prod) < sum(1 for ix in L.rows_of(g) if len(ix) > 1)
    unequal_two = all(len(ix) <= 2 for ix in L.rows_of(g)) and not equal_charges_somewhere
    assert (_rank(J) == dim) == unequal_two


def test_full_column_rank_witnesses():
    """Hand-picked: n_R <= 2 with unequal solved charges is full rank; a 3-production rule never is
    (3 logits per rule, 2 after the gauge, but only ONE direction per rule moves a rule-indexed target)."""
    g2 = scfg.Grammar.from_text('S -> "(" S ")" | "x" [cost=2]')
    p2 = g2.price()
    assert _rank(scfg.moves.charge_jacobian(p2)) == 1
    g3 = scfg.Grammar.from_text('S -> "a" | "b" [cost=1] | "c" [cost=3]')
    p3 = g3.price()
    assert _rank(scfg.moves.charge_jacobian(p3)) == 1 < 2  # rank 1 but the quotient has dimension 2: not full
    g0 = scfg.Grammar.from_text('S -> "a" | "b"')
    assert _rank(scfg.moves.charge_jacobian(g0.price())) == 0  # equal solved charges: no direction moves Γ̄


@pytest.mark.parametrize("name", ["right_linear", "mutual", "costs", "expression", "tangled"])
def test_gradient_descent_in_logits_keeps_every_iterate_safe(name):
    import grammars as GR

    g = getattr(GR, name)()
    p, gamma, m = instance(g, 2)
    def f(q):
        return float(q.solved_charge.array[g.start_index])
    cur = p
    vals = [f(cur)]
    for _ in range(12):
        gg = scfg.moves.charge_gradient(cur, None)
        grad = np.array([gg[(pr.rule, pr.index)] for pr in g.productions])
        step = 0.05 / max(np.max(np.abs(grad)), 1e-12)
        eta = np.asarray(scfg.moves.to_logits(cur).array) - step * grad
        cur = scfg.moves.from_logits(cur, eta)
        margin, resid = L.own_certificate(cur)
        assert margin > 0 and resid < 1e-8
        vals.append(f(cur))
    assert all(vals[i + 1] < vals[i] for i in range(len(vals) - 1)), vals


def _own_rows(g, gamma, m):
    gbar = O.solve_fixed_point(g, gamma, m)
    return O.output(g, gamma, m, gbar)[0]


def test_fisher_metric_pullback_couples_rules(grammar):
    """VI.20(b): `fisher_metric(q, "logits")` is the Fisher information of the derivation law from the start, i.e.
    `-∇² Σ_p t_s(p) ln P_η(p|R)` at the truth (my own solver, uses `t_s` held), and it equals `Dχᵀ F_out Dχ` with
    `F_out = diag(v_s(R)/P(p|R))` from my own visitation and `Dχ` my central differences of my own rows."""
    g = grammar
    p, gamma, m = instance(g, 21)
    F = scfg.moves.fisher_metric(p, "logits")
    eta = np.log(m / g.n[g.prod_rule])
    P = _own_rows(g, gamma, m)
    v = L.visits(g, P)
    D = np.zeros((len(P), len(eta)))
    for q in range(len(eta)):
        e = np.zeros(len(eta))
        e[q] = 1e-6
        D[:, q] = (_own_rows(g, gamma, _sig(g, eta + e)) - _own_rows(g, gamma, _sig(g, eta - e))) / 2e-6
    want = D.T @ ((v[g.prod_rule] / P)[:, None] * D)
    scale = np.max(np.abs(want)) + 1e-12
    assert np.max(np.abs(F.matrix - want)) < 1e-6 * scale
    assert np.allclose(F.output.array, v[g.prod_rule] / P, rtol=1e-8)


def test_fisher_metric_witness_nonzero_cross_entry():
    """W-VI.20(b): on `R1 -> R2 R2 | ε, R2 -> R1 R1 | ε` at the unit charge and equal shares the metric from R1 has a
    nonzero entry between the two rules' local coordinates."""
    g = scfg.Grammar.from_text('R1 -> R2 R2 | ""\nR2 -> R1 R1 | ""')
    p = g.price(charge=scfg.UnitCharge())
    F = scfg.moves.fisher_metric(p, "shares", start="R1")
    assert abs(F.matrix[0, 1]) > 0.2


@pytest.mark.parametrize("method", ["lm", "gauss_newton"])
def test_second_order_step_keeps_every_iterate_safe(grammar, method):
    """VI.21, VI.22: `moves.tune` toward the solved charges of another share vector (an achievable target): every
    iterate is certified safe by my own operator, the Armijo-searched objective never increases, and it falls by
    many orders (to zero at full rank; to the fibre below)."""
    g = grammar
    p, gamma, m = instance(g, 23)
    target = g.price(charge=gamma, shares=O.random_shares(g, np.random.default_rng(23), 0.6))
    run = scfg.moves.tune(p, target, method, max_rounds=60)
    obj = run.objective
    assert all(b <= a * (1 + 1e-12) + 1e-300 for a, b in itertools.pairwise(obj))
    margin, resid = L.own_certificate(run.priced)
    assert margin > 0 and resid < 1e-8
    assert obj[-1] <= 1e-8 * obj[0] + 1e-20


def test_emphasis_coordinates(grammar):
    """VI.27, III.23: the emphasis Jacobian of Γ̄ equals my central differences of my own solver at the charge
    `γ·e^h`, it is nonnegative; the emphasis metric's kernel is spanned by `null_emphasis` of the unit rule vectors
    (dimension |V|) and its rank is Σ(n_R - 1)."""
    g = grammar
    p, gamma, m = instance(g, 25)
    J = scfg.moves.charge_jacobian(p, wrt="emphasis")
    fd = np.zeros_like(J)
    for q in range(len(gamma)):
        e = np.zeros(len(gamma))
        e[q] = 1e-6
        fd[:, q] = (O.solve_fixed_point(g, gamma * np.exp(e), m) - O.solve_fixed_point(g, gamma * np.exp(-e), m)) / 2e-6
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(J - fd)) < 2e-5 * scale and np.all(-1e-12 * scale <= J)
    F = scfg.moves.fisher_metric(p, "emphasis").matrix
    Z = np.array([scfg.moves.null_emphasis(p, np.eye(len(g.n))[k]).array for k in range(len(g.n))]).T
    assert np.max(np.abs(F @ Z)) < 1e-9 * (np.max(np.abs(F)) + 1)
    assert _rank(Z) == len(g.n) and _rank(F) == int(np.sum(g.n - 1))


# --------------------------------------------------------------------------------------------- the cut arm (VI.19 (C3))
import l4families as F4  # noqa: E402
import l4oracle as L4  # noqa: E402

CUT_FAMS = {"below": F4.BelowCharge, "diversity": scfg.DiversityCharge, "kcomp": F4.KComp}


@pytest.mark.parametrize("fam", sorted(CUT_FAMS))
@pytest.mark.parametrize("seed", range(2))
def test_cut_arm_jacobian_and_gradient_on_the_cut_skeleton(grammar, fam, seed):
    """VI.19 at a cut pricing (the cut arm, IV.20(d)): the gradient of the cut solved charge Γ̄^cut with respect to the
    share logits at the frozen charge is the closed form on G_cut (my own cut skeleton, solver Jacobian and adjoint
    solve), equal to central finite differences of my own cut solver; per-rule sums are zero (gauge)."""
    g = grammar
    rng = np.random.default_rng([seed, 47])
    m = O.random_shares(g, rng, 0.8)
    p = g.price(charge=CUT_FAMS[fam](), shares=m)
    assert p.cut
    gc = L4.cut_grammar(g)
    gamma = p.charge.array
    J = scfg.moves.charge_jacobian(p)
    assert J.shape == (len(g.n), len(g.productions))
    eta = np.log(m / g.n[g.prod_rule])
    fd = fd_logit(gc, gamma, eta)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(J - fd)) < 5e-5 * scale, np.max(np.abs(J - fd))
    Jo, gbar, P, gbar_prod = own_jres(gc, gamma, m)
    assert np.max(np.abs(J - Jo)) < 1e-7 * scale
    for ix in L.rows_of(g):
        assert np.allclose(J[:, ix].sum(axis=1), 0.0, atol=1e-8 * scale)
    # the start's gradient by ONE adjoint solve on G_cut
    D = L.solver_jacobian(gc, gamma, m, gbar)
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    u = np.linalg.solve((np.eye(len(g.n)) - D).T, e)
    want = u[g.prod_rule] * P * (gbar_prod - gbar[g.prod_rule])
    got = scfg.moves.charge_gradient(p)
    assert np.allclose(np.array([got[(pr.rule, pr.index)] for pr in g.productions]), want, rtol=1e-6, atol=1e-9)
    a = rng.normal(size=len(g.n))
    gg = scfg.moves.charge_gradient(p, a)
    assert np.allclose(np.array([gg[(pr.rule, pr.index)] for pr in g.productions]), a @ Jo, rtol=1e-6, atol=1e-9)


@pytest.mark.parametrize("fam", ["below", "diversity"])
@pytest.mark.parametrize("name", ["right_linear", "mutual", "costs", "tangled"])
def test_cut_arm_gradient_descent_in_logits_keeps_every_iterate_safe(name, fam):
    """The first-order descent of the cut solved charge of the start in the logits: every iterate is a safe cut
    pricing by my own cut-skeleton judge (and its cut law is subcritical on G), and the objective falls."""
    import grammars as G
    g = getattr(G, name)()
    cur = g.price(charge=CUT_FAMS[fam](), shares=O.random_shares(g, np.random.default_rng(3), 0.5))
    def f(q):
        return q.solved_charge.array[g.start_index]
    vals = [f(cur)]
    for _ in range(10):
        gg = scfg.moves.charge_gradient(cur, None)
        grad = np.array([gg[(pr.rule, pr.index)] for pr in g.productions])
        step = 0.05 / max(np.max(np.abs(grad)), 1e-12)
        eta = np.asarray(scfg.moves.to_logits(cur).array) - step * grad
        cur = scfg.moves.from_logits(cur, eta)
        assert cur.cut
        L4.check_pricing(cur)
        assert O.rho(O.mean_matrix(g, cur.probabilities.array)) < 1.0
        vals.append(f(cur))
    assert all(vals[i + 1] <= vals[i] * (1 + 1e-12) for i in range(len(vals) - 1)), vals
