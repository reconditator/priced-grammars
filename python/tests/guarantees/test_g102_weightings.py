"""G102 - tree-automatic weightings are forgotten images (VII.D31, VII.56; `structure/weighting.py`, the machine drawer).

Guarantee G102 (quoted):

    "Tree-automatic weightings are forgotten images: a pricing output weighted by the run weight of a finite machine
    riding down the derivation (a constraint automaton, a reach label, a saturated counter, a window's tilt, a
    density), with the size-weighted total finite and not every weight zero, is the draw law of a weight table on the
    rooted labelled copy with the machine's states as labels, read on its live part — proper, strictly positive,
    subcritical, one door share vector at every positive charge, the labels forgotten; the drawing layer's operations
    as instances; a reading of the door, never a licence to reweight (VII.56)."

Guarantee G102: a pricing output weighted by the run weight of a finite machine, with the size-weighted total finite
and not every weight zero, is the draw law of a weight table on the rooted labelled copy (the machine's states as
labels), read on its live part (the trim part of the raw table, below) — proper, strictly positive, subcritical, one door share vector, the labels forgotten; the drawing layer's operations
as instances; a reading of the door, never a licence to reweight. Checked, against oracles written here (the runs
enumerated by brute force, the derivations enumerated by `reach_oracle.trees`, the witnesses' closed forms in exact
fractions):
  * THE RUNS (VII.56; PricedGrammars.Book.ChapterVII.ofReal_runWeight_eq_tsum_rootedCopy): `W(τ)` is the brute-force sum over every state assignment of the nodes;
  * WITNESS C (VII.56; PricedGrammars.Book.ChapterVII.witness_doubleStayExitGraph_weightingC_sizeTotal_top): `Z = Z²/3 + 3/4` has the double root 3/2 (exact); the product's total is 3/2 to
    1e-7 (a critical system: the floats leave it uncertified), its rows (1/2, 1/2) to 1e-7, proper and critical
    (exact); the size-weighted total is not certified finite, so no draw law; the offered size tilt at its radius
    (the same critical system) is refused by the drawer;
  * WITNESS N (VII.56; PricedGrammars.Book.ChapterVII.witness_graphN_runWeight_eq_two): `W = 2` on the three-node derivation, `1` on `b`; `Z = 3/2`; image masses 2/3, 1/3
    (1e-12), and the trim part's top-down draw matches them (chi-square);
  * WITNESS U (VII.56; PricedGrammars.Book.ChapterVII.witness_doubleStayExitGraph_weightingU_treeTotal_top): the copy `(S, 1)` has total `∞`, `Z = 1`, the size-weighted total `2` (= P's expected
    size), `(S, 1)` is not in the trim part, the image is `P`; from state 1 `Z = ∞`, the trim part is not formed
    while the raw table reaches `(S, 1)` (VII.56(a), PricedGrammars.Book.ChapterVII.finiteMachineWeighting_trim_theory: the parts differ);
  * WITNESS S (VII.56; PricedGrammars.Book.ChapterVII.witness_graphS_reached_copy_treeTotal_eq_zero): `(A, 1)` is reached through positive weight and has total 0; the raw live part is not
    trim, the trim part omits `(A, 1)`, `Z = 1`, the image is `P` (the drawer draws it: an offered automaton weighting);
  * THE DOOR (VII.56(b), PricedGrammars.Book.ChapterVII.finiteMachineWeighting_door_theory, oracle only): the trim part's named law imported by the chart is proper, positive and
    subcritical, its shares reprice to the rows at a second charge, and no public method returns them;
  * THE INSTANCES (VII.56(c)): the reach label (nondeterministic, `Z = 1`), CONSTRAIN (`Z = P(A)`), and the size
    tilt (`Z = Z_s(x)`) reproduce the existing drawers' densities; the full list is `tests/test_weighting.py`;
  * NEVER A LICENCE TO REWEIGHT (VII.56(d)): a caller's own weighting is a reading; the drawer refuses it.
Lean: the theorems of VII.56 and VII.D31 in `PricedGrammars.Book.ChapterVII`.
"""

import itertools
import math
from fractions import Fraction

import numpy as np
import pytest
from reach_oracle import base, preorder, trees
from test_draw_instances import chi_square_one
from witnesses import W_VII_56_C, W_VII_56_N, W_VII_56_S, W_VII_56_U

import scfg
from scfg import Drawer, Refused
from scfg.derivation import assemble
from scfg.structure import HeightWindow, Weighting
from scfg.structure.constrain import acceptance_probability


def derivations(priced, max_size):
    g = priced.grammar
    out = []
    for n in range(1, max_size + 1):
        for t in trees(g, g.start, n):
            out.append((assemble(g.productions, [g.production_positions[k] for k in preorder(t)]), t))
    return out


def brute_runs(weighting, raw_weight, derivation):
    """`Σ_runs α(root)·Π w`: every state assignment of the nodes, the raw weight callable read directly."""
    nodes = list(derivation.nodes())
    where = {id(n): i for i, n in enumerate(nodes)}
    total = 0.0
    for assign in itertools.product(weighting.states, repeat=len(nodes)):
        a = float(weighting.start_weight[weighting.index[assign[0]]])
        for n in nodes:
            if a == 0:
                break
            a *= raw_weight(assign[where[id(n)]], n.production, tuple(assign[where[id(c)]] for c in n.children))
        total += a
    return total


# -- the runs ---------------------------------------------------------------------------------------------------


def test_the_run_weight_is_the_sum_over_runs():
    """VII.56 (PricedGrammars.Book.ChapterVII.ofReal_runWeight_eq_tsum_rootedCopy): the dynamic programme against every state assignment (witness N; a three-state weighting on
    a branching grammar with weights depending on the state, the production and the child states)."""
    p = W_VII_56_N.priced()
    w = W_VII_56_N.weighting()
    for d, _ in derivations(p, 3):
        assert w.run_weight(d) == pytest.approx(brute_runs(w, W_VII_56_N.weight, d), rel=1e-12)

    def raw(q, prod, c):
        return (1 + q + prod.index) / (2 + sum(c)) if (q + sum(c)) % 2 == 0 else 0.25 * (q + 1)

    g = scfg.Grammar.from_text('S -> S S | A | "c"\nA -> "a" | A')
    three = Weighting((0, 1, 2), (0.5, 0.0, 2.0), raw)
    q = g.price()
    for d, _ in derivations(q, 5):
        assert three.run_weight(d) == pytest.approx(brute_runs(three, raw, d), rel=1e-12)


# -- the witnesses ----------------------------------------------------------------------------------------------


def test_witness_C_a_finite_total_with_a_critical_image():
    """VII.56, witness C (PricedGrammars.Book.ChapterVII.witness_doubleStayExitGraph_weightingC_sizeTotal_top): Z = 3/2 the double root of Z = Z²/3 + 3/4; rows (1/2, 1/2), proper and critical; no draw."""
    Z, (r0, r1) = W_VII_56_C.Z, W_VII_56_C.ROWS
    a, b = Fraction(1, 4) * Fraction(4, 3), Fraction(3, 4)  # P·w at the stay and at the exit
    assert a * Z * Z + b == Z and 1 - 4 * a * b == 0  # a root, and the only one (discriminant zero)
    assert a * Z * Z / Z == r0 and b / Z == r1 and r0 + r1 == 1 and 2 * r0 == 1  # proper, mean one: critical
    p = W_VII_56_C.priced()
    assert p.probabilities.array == pytest.approx(W_VII_56_C.LAW, abs=1e-15)  # a pricing output: the import
    prod = W_VII_56_C.weighting().product(p)
    assert prod.total == pytest.approx(1.5, abs=1e-7)
    assert not prod.certified  # the floats cannot certify a critical system
    rows = [r for _, _, r in prod.named_rows("S", 0)]
    assert rows == pytest.approx([0.5, 0.5], abs=1e-7)
    assert prod.size_finite() is not True
    with pytest.raises(Refused):
        prod.require_image()
    # the offered size tilt at the radius x_P = 2/√3 is the same critical system: refused by the drawer
    with pytest.raises(Refused):
        Drawer(p, Weighting.size_tilt(2 / math.sqrt(3)))


def test_witness_N_two_runs_on_one_derivation_add():
    """VII.56, witness N (PricedGrammars.Book.ChapterVII.witness_graphN_runWeight_eq_two): W = 2 on ⟨A⟩⟨A⟩ (three nodes), 1 on b; Z = 3/2; image odds (2/3, 1/3)."""
    p, w = W_VII_56_N.priced(), W_VII_56_N.weighting()
    prod = w.product(p)
    ds = derivations(p, 5)
    assert len(ds) == 2
    for d, _ in ds:
        assert w.run_weight(d) == (2.0 if d.size == 3 else 1.0)
        assert math.exp(prod.log_image_mass(d)) == pytest.approx(2 / 3 if d.size == 3 else 1 / 3, abs=1e-12)
    assert prod.total == pytest.approx(1.5, abs=1e-12) and prod.certified
    assert prod.log_total_bracket[0] <= math.log(1.5) <= prod.log_total_bracket[1]
    assert prod.size_total() == pytest.approx(3.5, abs=1e-12)  # 3·(1/2)·2 + 1·(1/2)·1
    rng = np.random.default_rng(102)
    drawn = [prod.draw(rng) for _ in range(20000)]
    law = {preorder(t): (2 / 3 if d.size == 3 else 1 / 3) for d, t in ds}
    cells, pvalue = chi_square_one(drawn, law, len(drawn))
    assert cells == 2 and pvalue > 1e-4


def test_witness_U_an_unreachable_copy_of_infinite_total():
    """VII.56, witness U (PricedGrammars.Book.ChapterVII.witness_doubleStayExitGraph_weightingU_treeTotal_top): Z(S, 1) = ∞, Z = 1, size-weighted total 2, (S, 1) outside the trim part, image P; from state 1
    Z = ∞ and the trim part is not formed while the raw table reaches (S, 1)."""
    p = W_VII_56_U.priced()
    prod = W_VII_56_U.weighting().product(p)
    assert prod.copy_total("S", True) == math.inf and prod.certified
    assert prod.total == pytest.approx(1.0, abs=1e-14)
    assert prod.size_total() == pytest.approx(p.expected_size(), rel=1e-12) == pytest.approx(2.0)
    assert prod.trim == (("S", False),)
    for d, t in derivations(p, 7):
        assert math.exp(prod.log_image_mass(d)) == pytest.approx(base(p, t), rel=1e-12)
    assert prod.trim_is_live() and prod.live_part_agrees()
    other = W_VII_56_U.weighting(start=True).product(p)
    assert other.total == math.inf and other.trim == () and other.raw_live == (("S", True),)
    assert not other.trim_is_live() and not other.live_part_agrees()


def test_witness_S_a_copy_of_total_zero_is_trimmed():
    """VII.56, witness S (PricedGrammars.Book.ChapterVII.witness_graphS_reached_copy_treeTotal_eq_zero): (A, 1) reached through the tuple (0, 1), total 0; the raw live part is not trim; the trim part
    omits (A, 1); Z = 1; the drawer draws P."""
    p, w = W_VII_56_S.priced(), W_VII_56_S.weighting()
    prod = w.product(p)
    assert ("A", True) in prod.raw_live and prod.copy_total("A", True) == 0.0
    assert any(c == (False, True) for _, c, x in prod.table("s", False) if x > 0)
    assert not prod.trim_is_live() and not prod.live_part_agrees()
    assert prod.trim == (("s", False), ("A", False))
    assert prod.total == pytest.approx(1.0, abs=1e-14)
    (d, t), = derivations(p, 5)
    assert w.run_weight(d) == 1.0 and math.exp(prod.log_image_mass(d)) == pytest.approx(1.0)
    drawer = Drawer(p, w)
    assert drawer.kind == "machine" and set(drawer.draws(50, seed=1)) == {d}


# -- the door (oracle only) -------------------------------------------------------------------------------------


@pytest.mark.parametrize("make", [lambda p: Weighting.of_reach(p, "A", 2),
                                  lambda p: Weighting.of_automaton(HeightWindow(2, 4)),
                                  lambda p: Weighting.size_tilt(1.05)])
def test_the_trim_part_has_one_door_share_vector(make):
    """VII.56(b) (PricedGrammars.Book.ChapterVII.finiteMachineWeighting_door_theory): the trim part's named law, read by the chart, is proper, strictly positive and subcritical; the
    shares it reads reprice the rows at a second positive charge; no public method hands them back (a share vector enters a grammar only as a share vector, from a law by the chart or from counts by the share map)."""
    g = scfg.Grammar.from_text('S -> S S | A | "c"\nA -> "a" | "b" A')
    p = scfg.UnitBase().build(g)
    drawer = Drawer(p, make(p))
    priced, prod = drawer.oracle()
    grammar, rows, _ = prod.trim_grammar()
    assert priced.grammar == grammar
    assert priced.probabilities.array == pytest.approx(np.exp(rows), abs=1e-10)
    assert np.all(priced.probabilities.array > 0)
    assert priced.expected_size() < math.inf
    assert drawer._door_share_vector() is priced.shares
    again = grammar.import_probabilities(np.exp(rows), charge=scfg.UnitCharge())
    assert again.probabilities.array == pytest.approx(np.exp(rows), abs=1e-10)
    assert not any("door" in name for name in dir(drawer) if not name.startswith("_"))


# -- the instances ----------------------------------------------------------------------------------------------


def test_the_drawing_layer_operations_are_instances():
    """VII.56(c), its reach, CONSTRAIN, size-tilt and density instances: the machine's density
    `ln W − ln Z` is the existing drawer's on 300 draws; Z = 1, P(A), Z_s(x)."""
    g = scfg.Grammar.from_text('S -> S S | R | "a"\nR -> "b"')
    p = g.price()
    ds = p.sample(300, seed=7)
    reach = Drawer(p, Weighting.of_reach(p, "R", 2))
    assert reach.law.total == pytest.approx(1.0, abs=1e-12)
    a = HeightWindow(2, 5)
    cons = Drawer(p, Weighting.of_automaton(a))
    assert cons.law.total == pytest.approx(acceptance_probability(p, a), rel=1e-10)
    for d in ds:
        assert reach.log_density(d) == pytest.approx(Drawer(p).reach("R", 2).log_density(d), abs=1e-10)
        ref = Drawer(p, a).log_density(d)
        assert cons.log_density(d) == pytest.approx(ref, abs=1e-10) if np.isfinite(ref) else cons.log_density(d) == -np.inf
    from scfg.draw import log_probability
    from scfg.moves.laws import size_tilt
    from scfg.named import log_tree_total

    x = 1.08
    tilt = Drawer(p, Weighting.size_tilt(x))
    Zx = math.exp(log_tree_total(g, math.log(x) + np.log(p.probabilities.array)).log[g.start_index])
    assert tilt.law.total == pytest.approx(Zx, rel=1e-10)
    tilted = size_tilt(p, x)
    for d in ds[:100]:
        assert tilt.log_density(d) == pytest.approx(log_probability(tilted, d) - log_probability(p, d), abs=1e-9)


def test_never_a_licence_to_reweight():
    """VII.56(d): a weighting the program does not offer is a reading — its product reads, the drawer refuses."""
    p = W_VII_56_N.priced()
    w = W_VII_56_N.weighting()
    assert not w.offered
    assert w.product(p).total == pytest.approx(1.5)
    with pytest.raises(Refused, match=r"VII.56"):
        Drawer(p, w)
