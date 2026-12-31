"""G50 - expected production counts satisfying flow conservation and positivity are the counts of exactly one pricing.

Guarantee G50 (quoted):

    "Expected production counts satisfying flow conservation and positivity are the expected counts of exactly one
    priced grammar at the given charge, obtained in closed form."

(VI.24: (a) feasibility is the flow check, root mass 𝟙_s; (b) the share vector m^N_p = n_R N(p) γ_{Γ̄_N}(p) / (N(R) Γ̄_N(R))
with Γ̄_N the solution of the count system of N, and Γ̄_{gamma, m^N} = Γ̄_N; (c) zero targets give the mask's pricing and m0 at
rules with N(R) = 0.)

Checked at random charges and shares on every battery shape, with my own expected uses, count system and share map:
  * EXISTENCE AND UNIQUENESS: take N = the expected uses U(p) = v_s(R) P(p|R) of a random pricing; `from_expected_counts`
    returns that pricing's shares (at the same charge) - the only pricing with these counts - and at another charge it
    returns the pricing of the SAME LAW (outputs equal) at the other charge's shares (my chart read-off);
  * CLOSED FORM: the shares equal m^N_p = n_R N(p) γ_{Γ̄_N}(p) / (N(R) Γ̄_N(R)) computed by my own count system, and the result's
    solved charges are Γ̄_N;
  * the result's expected uses (my oracle on its output rows) are N, and its output is the ratio N(p)/N(R);
  * a sum of flow-conserving vectors is flow-conserving: the convex mixture of two pricings' expected uses
    lambda U_P + (1 - lambda) U_Q is accepted and read back exactly (interpolating whole-derivation counts is safe);
  * REFUSALS: counts that break flow are refused (`Refused`, naming a rule where my flow residual is nonzero); a
    vector with a wrong root mass (2U) is refused; negative counts are `InvalidArgument`;
  * ZERO TARGETS (c): the expected uses of a law with a production at zero (its row renormalised, a masked law) are
    read back as the pricing of the support mask: the output on every kept production is the law's.
The statement is about `from_expected_counts` as an exact inverse; no statistical element.

VI.24(e) (frequency targets, G50's Part clause): "f is attained at some finite expected size iff f(R) = Σ_q f(q) c_q(R) at
every R ≠ s and a_f := f(s) − Σ_q f(q) c_q(s) > 0; then the expected size is 1/a_f and N = f/a_f. Targets
with a_f = 0 ... are attained by no admissible grammar". Checked with `from_frequencies`: the node frequencies
U/Σ U of a random pricing (my expected uses) return that pricing's shares, with expected size 1/a_f (my a_f) equal to
the pricing's own; f given unnormalised reads the same; a frequency moved off balance is refused naming a rule my
balance check flags; on S -> S S | "a" f = (0.3, 0.7) gives expected size 2.5 and P(S S) = 0.3, f = (1/2, 1/2) is the
singular point (a_f = 0, refused); at the Diversity charge (cut arm) the cut law's node frequencies are read back.
"""

import re

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg


def as_dict(g, N):
    return {(pr.rule, pr.index): float(N[i]) for i, pr in enumerate(g.productions)}


@pytest.mark.parametrize("seed", range(4))
def test_one_pricing_per_flow_conserving_count_vector(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.9)
    N = L.uses(g, inst.P)
    assert np.max(np.abs(L.flow_residual(g, N))) < 1e-9  # my own check that U conserves flow with root mass 𝟙_s
    q = scfg.from_expected_counts(g, N, charge=inst.gamma)
    assert np.allclose(q.shares.array, inst.m, rtol=1e-7)  # exactly the original (unique) share vector
    assert np.allclose(q.charge.array, inst.gamma)
    # closed form m^N_p = n_R N(p) γ_{Γ̄_N}(p) / (N(R) Γ̄_N(R)), Γ̄_N from my count system
    gbar_N, vis = L.count_system(g, inst.gamma, N)
    gamma_N = O.through_of(g, inst.gamma, gbar_N)
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))
    closed = g.n[g.prod_rule] * N * gamma_N / (NR[g.prod_rule] * gbar_N[g.prod_rule])
    assert np.allclose(q.shares.array, closed, rtol=1e-8)
    assert np.allclose(q.solved_charge.array, gbar_N, rtol=1e-7)
    # the output is N(p)/N(R), the expected uses of the result are N
    assert np.allclose(q.probabilities.array, N / NR[g.prod_rule], rtol=1e-7)
    Pq = q.probabilities.array
    assert np.allclose(L.uses(g, Pq), N, rtol=1e-7)
    # at another charge: the same law, the shares my chart reads off there
    rng = np.random.default_rng(seed)
    gam2 = O.random_charge(g, rng, 1e-2, 1e2)
    q2 = scfg.from_expected_counts(g, as_dict(g, N), charge=gam2)
    assert np.allclose(q2.probabilities.array, inst.P, rtol=1e-6)
    assert np.allclose(q2.shares.array, O.read_off(g, gam2, inst.P), rtol=1e-6)


@pytest.mark.parametrize("seed", range(3))
def test_sum_of_flow_conserving_vectors_is_accepted(grammar, seed):
    g = grammar
    a, b = L.thin(g, seed=seed + 1, rho_max=0.9), L.thin(g, seed=seed + 7, spread=1.2, rho_max=0.9)
    lam = 0.3
    N = lam * L.uses(g, a.P) + (1 - lam) * L.uses(g, b.P)
    assert np.max(np.abs(L.flow_residual(g, N))) < 1e-9
    q = scfg.from_expected_counts(g, N, charge=a.gamma)
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))
    assert np.allclose(q.probabilities.array, N / NR[g.prod_rule], rtol=1e-6)
    assert np.allclose(L.uses(g, q.probabilities.array), N, rtol=1e-6)
    assert L.own_rho_of_priced(q)[0] < 1.0


@pytest.mark.parametrize("seed", range(3))
def test_counts_that_break_flow_are_refused_naming_a_rule(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.9)
    N = L.uses(g, inst.P)
    rng = np.random.default_rng(seed)
    bad = N.copy()
    bad[rng.integers(len(bad))] *= 1.3
    res = L.flow_residual(g, bad)
    if np.max(np.abs(res)) < 1e-6:
        pytest.skip("the perturbation happened to leave flow conserved")
    with pytest.raises(scfg.Refused) as ei:
        scfg.from_expected_counts(g, bad, charge=inst.gamma)
    named = re.findall(r"rule '([^']+)'", str(ei.value))
    assert named and any(abs(res[g.rule_index(r)]) > 1e-9 for r in named), (str(ei.value), res)
    with pytest.raises(scfg.Refused):
        scfg.from_expected_counts(g, 2.0 * N, charge=inst.gamma)  # root mass 2: not "root mass 𝟙_s"


def test_negative_counts_are_invalid():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    with pytest.raises(scfg.InvalidArgument):
        scfg.from_expected_counts(g, [-0.5, 1.5])


def _match(g, gr):
    """For each production of the restricted grammar `gr`, its index in `g` (unique by rule, body, cost)."""
    out = []
    for pr in gr.productions:
        hits = [i for i, o in enumerate(g.productions) if (o.rule, o.body, o.cost) == (pr.rule, pr.body, pr.cost)]
        if len(hits) != 1:
            return None
        out.append(hits[0])
    return out


@pytest.mark.parametrize("seed", range(6))
def test_zero_targets_read_back_the_mask(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.8)
    rng = np.random.default_rng(seed)
    multi = [ix for ix in L.rows_of(g) if len(ix) > 1]
    if not multi:
        pytest.skip("no rule has two productions")
    ix = multi[rng.integers(len(multi))]
    kill = int(rng.choice(ix))
    Q = inst.P.copy()
    Q[kill] = 0.0
    Q[ix] /= Q[ix].sum()
    if O.rho(O.mean_matrix(g, Q)) >= 0.99:
        pytest.skip("the masked law is (nearly) critical")
    N = L.uses(g, Q)
    if np.max(np.abs(L.flow_residual(g, N))) > 1e-8:
        pytest.skip("the masked law does not finish from the start on this shape")
    try:
        q = scfg.from_expected_counts(g, N, charge=inst.gamma)
    except scfg.Refused as e:
        pytest.fail(f"a flow-conserving anchored count vector with zeros was refused: {e}")
    mt = _match(g, q.grammar)
    if mt is None:
        pytest.skip("the support has indistinguishable parallel productions")
    rho, P = L.own_rho_of_priced(q)
    assert rho < 1.0
    assert np.allclose(P, Q[mt], rtol=1e-6, atol=1e-12)  # the output on every kept production is the masked law's
    # every production with positive count is kept, the killed one is not
    assert kill not in mt
    assert all(i in mt for i in range(len(N)) if N[i] > 1e-12)


# ----------------------------------------------------------------------------------- frequency targets (VI.24(e))
def _a_f(g, f):
    s = g.start_index
    return float(np.bincount(g.prod_rule, f, minlength=len(g.n))[s] - g.C[:, s] @ f)


@pytest.mark.parametrize("seed", range(3))
def test_frequency_targets_read_back_the_pricing(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 11, rho_max=0.9)
    U = L.uses(g, inst.P)
    f = U / U.sum()
    a_f = _a_f(g, f)
    assert a_f == pytest.approx(1 / U.sum(), rel=1e-9)                     # my root mass: 1/(expected size)
    q = scfg.from_frequencies(g, f, charge=inst.gamma)
    assert np.allclose(q.shares.array, inst.m, rtol=1e-7)
    assert q.expected_size() == pytest.approx(1 / a_f, rel=1e-7)
    assert np.allclose(scfg.from_frequencies(g, 7.5 * f, charge=inst.gamma).shares.array, inst.m, rtol=1e-7)
    off = f.copy()
    k = int(np.argmax(f))
    off[k] *= 1.1
    off = off / off.sum()
    mass = np.bincount(g.prod_rule, off, minlength=len(g.n))
    inflow = g.C.T @ off
    flagged = {g.rules[r] for r in range(len(g.n)) if r != g.start_index and abs(mass[r] - inflow[r]) > 1e-9 * max(mass[r], inflow[r])}
    if flagged:
        with pytest.raises(scfg.Refused, match="do not balance at rule") as err:
            scfg.from_frequencies(g, off, charge=inst.gamma)
        assert any(f"'{r}'" in str(err.value) for r in flagged)


def test_frequency_target_witness_and_the_singular_point():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    q = scfg.from_frequencies(g, [0.3, 0.7])
    assert q.expected_size() == pytest.approx(2.5, rel=1e-10)
    assert q.probabilities.array == pytest.approx([0.3, 0.7], rel=1e-10)
    with pytest.raises(scfg.Refused, match="singular point"):
        scfg.from_frequencies(g, [0.5, 0.5])
    with pytest.raises(scfg.Refused):
        scfg.from_frequencies(g, [0.6, 0.4])                               # a_f < 0: no root mass
    with pytest.raises(scfg.InvalidArgument):
        scfg.from_frequencies(g, [-0.1, 1.1])


def test_frequency_targets_at_the_cut_arm():
    from scfg.families import DiversityCharge
    g = scfg.Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    p = g.price(charge=DiversityCharge())
    U = L.uses(g, p.probabilities.array)
    q = scfg.from_frequencies(g, U / U.sum(), charge=DiversityCharge())
    assert q.cut and np.allclose(q.shares.array, p.shares.array, rtol=1e-7)
    assert q.expected_size() == pytest.approx(U.sum(), rel=1e-7)
