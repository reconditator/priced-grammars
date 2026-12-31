"""The caller's surface: names, the one result convention, errors, discoverability, imports.

Each test checks one promise of docs/GUIDE.md: "Types you will hold", the keyword table and the errors table.
"""

import ast
import importlib
import pathlib
import re
import subprocess
import sys

import numpy as np
import pytest

import scfg
from scfg import Grammar

PACKAGE = pathlib.Path(scfg.__file__).resolve().parent
ARITH = '''
expr -> expr "+" term | term
term -> term "*" factor | factor
factor -> "x" | "1" | "(" expr ")"
'''


@pytest.fixture(scope="module")
def p():
    return Grammar.from_text(ARITH).price()


@pytest.fixture(scope="module")
def q():
    return Grammar.from_text('n -> "0" | "1" n').price()


# -- every raise is a ScfgError ----------------------------------------------------------------------

RAW = {"ValueError", "KeyError", "IndexError", "TypeError", "RuntimeError", "LookupError",
       "ArithmeticError", "ZeroDivisionError", "OverflowError", "Exception", "ScfgError", "AssertionError",
       "NotImplementedError"}


def test_no_raw_builtin_raise_in_the_package():
    """Every exception the package raises on purpose is a ScfgError subclass that names what failed."""
    offenders = []
    for path in sorted(PACKAGE.rglob("*.py")):
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Raise) and node.exc is not None:
                exc = node.exc.func if isinstance(node.exc, ast.Call) else node.exc
                if isinstance(exc, ast.Name) and exc.id in RAW:
                    offenders.append(f"{path.relative_to(PACKAGE)}:{node.lineno} raise {exc.id}")
    assert offenders == []


def test_out_of_range_is_an_index_error_and_a_scfg_error():
    c = scfg.Canonical(Grammar.from_text('S -> "a" | "b"'))
    with pytest.raises(scfg.OutOfRange) as err:
        c.at(2)
    assert isinstance(err.value, IndexError) and isinstance(err.value, scfg.ScfgError)


def test_wrong_kinds_say_what_to_pass(p, q):
    with pytest.raises(scfg.WrongType, match=r"mixture=\[0.3, 0.7\]"):
        scfg.union(p, q, [0.3, 0.7])
    with pytest.raises(scfg.WrongType, match=r"\.price\(\)"):
        scfg.union(p.grammar, q)
    with pytest.raises(scfg.WrongType, match=r"price"):
        scfg.union(p, q.grammar)
    with pytest.raises(scfg.WrongType, match=r"\(rule, i\) pairs"):
        p.mask("factor")
    with pytest.raises(scfg.WrongType, match=r"\(rule, i\) pairs"):
        p.mask([("factor", 1), "term"])
    from scfg.structure import Law
    with pytest.raises(scfg.WrongType, match=r"Law\(\)"):
        p.mask(("factor", 1), shares=Law)


# -- one result convention ------------------------------------------------------------------------


def test_every_record_exposes_priced_and_functions_accept_records(p):
    change = p.mask(("factor", 1))
    assert not hasattr(change, "result")  # `.priced` is the one name
    assert change.grammar is change.priced.grammar
    fit = scfg.estimate(p.grammar, p.sample(50, seed=1))
    assert fit.grammar is fit.priced.grammar
    assert p.divergence(fit) == pytest.approx(p.divergence(fit.priced))
    assert scfg.measure.entropy(change) == pytest.approx(change.priced.entropy())
    target = p.with_expected_size(15)
    assert scfg.measure.expected_size(target) == pytest.approx(15)
    assert scfg.mix(p, change.undo(), 0.5).grammar == p.grammar
    assert scfg.estimate(change, []).priced.grammar == change.priced.grammar


def _readers_of_a_pricing():
    """The public functions of `moves`, `estimation` and `sweep` that take a pricing: name -> a call on one (`r`), the
    other arguments fixed. `test_every_public_reader_of_a_pricing_is_in_the_table` keeps the table whole."""
    from scfg import estimation as E
    from scfg import moves as M
    from scfg import sweep as W
    from scfg.sweep import laps as L

    def flat_counts(priced):
        return np.ones(len(priced.grammar.productions))

    def expected_uses(priced):
        return 9 * scfg.measure.production_visits(priced).array

    def split(r):
        return r.priced.duplicate("factor", "parent")

    return {
        M: {
            "charge_gradient": lambda r: M.charge_gradient(r),
            "charge_hessian": lambda r: M.charge_hessian(r, 2 * r.priced.solved_charge.array),
            "charge_jacobian": lambda r: M.charge_jacobian(r),
            "count_log_likelihood": lambda r: M.count_log_likelihood(r, flat_counts(r)),
            "emphasis_gradient": lambda r: M.emphasis_gradient(r),
            "escort": lambda r: M.escort(r, 1.1),
            "escort_certificate": lambda r: M.escort_certificate(r, 1.1),
            "fisher_metric": lambda r: M.fisher_metric(r).matrix,
            "fit_gradient": lambda r: M.fit_gradient(r, flat_counts),
            "from_logits": lambda r: M.from_logits(r, np.zeros(len(r.grammar.productions))),
            "geometric_mix": lambda r: M.geometric_mix(r, r, 0.5),
            "jacobian_conditioning": lambda r: M.jacobian_conditioning(r),
            "jacobian_determinants": lambda r: M.jacobian_determinants(r),
            "loglik_gradient": lambda r: M.loglik_gradient(r, flat_counts(r)),
            "mix": lambda r: M.mix(r, r, 0.5),
            "model_gradient": lambda r: M.model_gradient(r, flat_counts(r), np.eye(len(r.grammar.productions))),
            "moment_hessian": lambda r: M.moment_hessian(r),
            "null_emphasis": lambda r: M.null_emphasis(r, np.ones(len(r.grammar.rules))),
            "rows_jacobian": lambda r: M.rows_jacobian(r),
            "shrink": lambda r: M.shrink(r, 0.1),
            "size_tilt": lambda r: M.size_tilt(r, 0.9),
            "statistic_gradient": lambda r: M.statistic_gradient(r),
            "statistic_jacobian": lambda r: M.statistic_jacobian(r),
            "temper": lambda r: M.temper(r, 2.0, toward=r),
            "to_logits": lambda r: M.to_logits(r),
            "tune": lambda r: M.tune(r, r).priced,
        },
        E: {
            "em": lambda r: E.em(r, expected_uses, 2).priced,
            "em_round": lambda r: E.em_round(r, expected_uses(r), base=r),
            "local_round": lambda r: E.local_round(r, r.priced.sample(5, seed=1)),
            "estimate": lambda r: E.estimate(r, []),
            "expected_fit": lambda r: E.expected_fit(r, expected_uses(r))(r),
            "fisher_information": lambda r: E.fisher_information(r).matrix,
            "generalised_em": lambda r: E.generalised_em(r, expected_uses, 1, lambda *_: None).priced,
            "install": lambda r: E.install(r, r.priced.shares.array),
            "limit_covariance": lambda r: E.limit_covariance(r).matrix,
            "map_em": lambda r: E.map_em(r, expected_uses, 1, 2.0, prior=r).priced,
            "map_round": lambda r: E.map_round(r, expected_uses(r), 2.0, prior=r),
            "map_row_bound": lambda r: E.map_row_bound(r, 2.0, 30, 5.0),
            "merge_back": lambda r: E.merge_back(split(r), split(r), base_shares=r),
            "mixture_merge": lambda r: E.mixture_merge(split(r), split(r), base_shares=r),
            "offer": lambda r: E.offer(r, expected_uses(r), r),
            "offer_mixture": lambda r: E.offer_mixture(r, expected_uses(r), 0.5, other=r),
            "offer_partial": lambda r: E.offer_partial(r, expected_uses(r), ["factor"]),
            "prior_counts": lambda r: E.prior_counts(r, 3.0),
            "refined_shares": lambda r: E.refined_shares(r, split(r)),
            "WithPrior": lambda r: E.estimate(r, [], E.WithPrior(2.0, base=r)),
            "PseudoShares": lambda r: E.estimate(r, [], E.PseudoShares(1.0, base=r)),
        },
        W: {
            "order_one_gap": lambda r: W.order_one_gap(r),
            "Sweep": lambda r: W.Sweep(r, budget=0.2).stage(1).strength,
            "EnumerationSweep": lambda r: W.EnumerationSweep(r, order="probability").draw(3),
        },
        L: {
            "Laps": lambda r: L.Laps(r, budget=0.2).stage(1).ranges,
            "ForcedLaw": lambda r: L.ForcedLaw(r).expected_size(),
            "cross_collision": lambda r: L.cross_collision(r, r).value,
            "pair_mass": lambda r: L.pair_mass(r, r).value,
            "head_mass_bracket": lambda r: L.head_mass_bracket(r, L.heavy_head(r, 0.1, 50)),
            "heavy_head": lambda r: L.heavy_head(r, 0.1, 50).derivations,
            "largest_exit_stay": lambda r: L.largest_exit_stay(r),
        },
    }


READERS = [(module, name) for module, calls in _readers_of_a_pricing().items() for name in calls]


@pytest.mark.parametrize("module, name", READERS, ids=[f"{m.__name__}.{n}" for m, n in READERS])
def test_a_reader_of_a_pricing_reads_a_record(module, name, p):
    call = _readers_of_a_pricing()[module][name]
    fit = scfg.shrink(scfg.estimate(p.grammar, p.sample(50, seed=1)), 0.1)
    change = p.mask(("factor", 1))
    for record in (fit, change):
        assert type(record).__name__ in ("Estimate", "Change")
        call(record)


def test_every_public_reader_of_a_pricing_is_in_the_table():
    """A public function whose first argument is a pricing (or a grammar or pricing: `source`) has its call in the table."""
    import inspect
    for module in _readers_of_a_pricing():
        for name in module.__all__:
            value = getattr(module, name)
            if not (inspect.isfunction(value) or (isinstance(value, type) and not hasattr(value, "__dataclass_fields__"))):
                continue
            arguments = list(inspect.signature(value).parameters)[:1]
            if arguments and arguments[0] in ("priced", "current", "p", "q", "prior", "source"):
                assert name in {n for table in _readers_of_a_pricing().values() for n in table} | {"ExpectedFit"}, name


def test_eliminate_units_returns_one_change_that_undoes_all(p):
    change = p.eliminate_units([("expr", 1), ("term", 1)])
    assert isinstance(change, scfg.Change) and len(change.steps) == 2
    assert change.steps[-1].priced is change.priced
    final = change.priced.grammar
    assert ["term"] not in [list(prod.body) and list(prod.refs) for prod in final.rule("expr")
                            if len(prod.body) == 1]
    assert ["factor"] not in [list(prod.refs) for prod in final.rule("term") if len(prod.body) == 1]
    back = change.undo().priced
    assert back.grammar == p.grammar
    np.testing.assert_allclose(back.probabilities.array, p.probabilities.array, rtol=1e-9)
    assert set(change.correspondence) == {prod.key for prod in change.priced.grammar.productions}
    assert all(set(o) <= {prod.key for prod in p.grammar.productions} for o in change.correspondence.values())


# -- one word, one meaning --------------------------------------------------------------------------


def test_shares_accepts_a_plain_share_vector_as_given(p):
    from scfg.structure import Given
    a = p.mask(("factor", 1), shares={"factor": [1.5, 0.5]}).priced
    b = p.mask(("factor", 1), shares=Given({"factor": [1.5, 0.5]})).priced
    np.testing.assert_array_equal(a.shares.array, b.shares.array)
    assert p.mask(("factor", 1), shares=None).priced.shares.array.tolist() == \
        p.mask(("factor", 1)).priced.shares.array.tolist()


def test_enumerate_first_and_count(p):
    first = scfg.enumerate(p, first=0, count=8)
    assert scfg.enumerate(p, first=3, count=2) == first[3:5]
    with pytest.raises(TypeError):
        scfg.enumerate(p, start=3, count=2)  # `start=` names a rule everywhere; positions are `first=`
    with pytest.raises(scfg.InvalidArgument):
        scfg.enumerate(p, first=-1)
    with pytest.raises(scfg.InvalidArgument, match="order"):
        scfg.enumerate(p, order="sideways")


def test_counts_reads_its_charge_like_every_charge_argument(p):
    from scfg.estimation import counts
    corpus = p.sample(20, seed=2)
    by_family = counts(p.grammar, corpus, scfg.StepCharge())
    by_array = counts(p.grammar, corpus, p.charge.array)
    np.testing.assert_allclose(by_family.subtree_charge, by_array.subtree_charge)


def test_product_skeleton_is_the_bare_product():
    import scfg.structure.constrain as constrain_module
    from scfg.structure import NodeCounter, product_skeleton
    assert constrain_module.Constrain is scfg.structure.Constrain  # the module holds CONSTRAIN itself
    assert not hasattr(scfg, "constrain") or "constrain" not in scfg.__all__
    g = Grammar.from_text('S -> S S | "a"')
    assert product_skeleton(g, NodeCounter(4)).grammar is not None


def test_the_union_start_is_a_reserved_spelling(q):
    g = Grammar.from_text('union -> "u" | "v" union').price()
    u = scfg.union(g, q, mixture=[0.3, 0.7]).priced
    assert u.grammar.start == "union*" and "union" in u.grammar.rules
    assert u.probability("union*", 0) == pytest.approx(0.3)


# -- placement and discoverability -----------------------------------------------------------


def test_one_grammar_changes_are_methods(p):
    from scfg.structure import HeightAutomaton, SizeWindow
    assert p.exact_depth_limit(3).priced.grammar is not None
    assert 0 < p.acceptance_probability(SizeWindow(5, 20)) < 1
    assert p.ramped(3, 4).priced.grammar.start == "union*"
    c = p.constrain(HeightAutomaton(4), start_states=None, max_productions=10_000)
    assert c.priced.grammar is not None


def test_print_shows_each_production_index_and_productions_lists_keys(p):
    text = str(p)
    assert re.split(r"\s{2,}", text.splitlines()[1])[:4] == ["rule", "solved charge", "i", "production"]
    assert "2  \"(\" expr \")\"" in text
    assert p.productions[4].key == ("factor", 0)
    assert repr(p.productions[0]) == "Production(('expr', 0): expr \"+\" term)"
    assert str(p.productions[0]) == "('expr', 0) expr \"+\" term"


def test_with_expected_size_is_the_closest_law_at_that_size(p):
    ans = p.with_expected_size(15)
    assert ans.priced.expected_size() == pytest.approx(15)
    same = scfg.count_conditions(p, [scfg.Expect.total_size() == 15])
    np.testing.assert_allclose(ans.priced.shares.array, same.priced.shares.array)
    met = p.with_expected_size(p.expected_size())
    assert abs(met.multipliers[0]) < 1e-9 and met.divergence < 1e-12


# -- the namespace and its import ---------------------------------------------------------


def test_top_level_namespace():
    for inner in ("PricingBelow", "ProbabilityOrder", "em_round", "PositivityConditionReport", "constrain"):
        assert inner not in scfg.__all__  # reached through the module that defines it
    for name in scfg.__all__:
        assert getattr(scfg, name) is not None
    assert {"measure", "estimation", "enumeration", "Grammar", "Sweep"} <= set(dir(scfg))
    from scfg import Grammar as G2
    assert G2 is Grammar
    from scfg.enumeration import Canonical
    from scfg.estimation import PlugIn
    assert scfg.estimation.PlugIn is PlugIn and scfg.enumeration.Canonical is Canonical


def test_estimate_and_enumerate_are_functions_and_their_packages_have_other_names():
    assert callable(scfg.estimate) and not isinstance(scfg.estimate, type(sys))
    assert callable(scfg.enumerate) and not isinstance(scfg.enumerate, type(sys))
    for name in ("scfg.estimate", "scfg.enumerate", "scfg.kbest"):  # functions, not modules
        with pytest.raises(ModuleNotFoundError):
            importlib.import_module(name)
    assert callable(scfg.estimate) and callable(scfg.enumerate)  # a failed import rebinds nothing


def test_import_is_lazy_and_help_works():
    code = ("import sys, scfg; assert 'scfg.measure' not in sys.modules and 'scipy' not in sys.modules; "
            "import pydoc; text = pydoc.render_doc(scfg); assert 'PricedGrammar' in text")
    subprocess.run([sys.executable, "-c", code], check=True, timeout=120)
