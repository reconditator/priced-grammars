"""Charges: the family interfaces, the step and unit charges, fixed charges, the positivity condition check."""

import numpy as np
import pytest

from grammars import BATTERY, chain, costs
from scfg import (
    ChargeFamily,
    ComponentCharge,
    DataCharge,
    Grammar,
    GrammarError,
    ProductionContent,
    Ref,
    Refused,
    StepCharge,
    UnitCharge,
    WrongType,
    check_family,
)
from scfg.charge import Resolved, require_data, resolve


def test_step_and_unit_values():
    g = costs()
    assert np.allclose(StepCharge().evaluate(g), 1 + g.cost)
    assert np.allclose(UnitCharge().evaluate(g), 1.0)
    assert np.allclose(resolve(None, g).values, 1 + g.cost)


def test_laws_at_change_are_fixed_by_interface():
    assert StepCharge.law_at_change == "carried" and UnitCharge.law_at_change == "carried"
    assert ComponentCharge.law_at_change == "re-based"
    assert issubclass(DataCharge, ChargeFamily) and issubclass(ComponentCharge, ChargeFamily)


def test_fixed_charges():
    g = Grammar.from_text('S -> S S | "a"')
    assert resolve([2.0, 0.5], g).values.tolist() == [2.0, 0.5]
    assert resolve({("S", 0): 2.0, ("S", 1): 0.5}, g).values.tolist() == [2.0, 0.5]


def test_resolve_is_the_one_reading_of_a_charge():
    """A data family is evaluated (not cut), a fixed charge has no family, a `Resolved` passes."""
    g = Grammar.from_text('S -> S S | "a"')
    r = resolve(StepCharge(), g)
    assert not r.cut and r.family == StepCharge() and r.solution is None
    f = resolve([2.0, 0.5], g)
    assert f.family is None and not f.cut
    assert resolve(f, g) is f
    with pytest.raises(GrammarError):
        resolve(Resolved(np.ones(3)), g)


class Ones(ComponentCharge):
    """Test component family: γ ≡ 1 on every component."""

    def of_component(self, grammar, component, below):
        return np.ones(int(np.isin(grammar.prod_rule, component).sum()))


def test_component_family_resolves_frozen_on_the_cut_and_require_data_refuses_it():
    g = Grammar.from_text('S -> S S | "a"')
    r = resolve(Ones(), g)
    assert r.cut and isinstance(r.family, Ones)
    assert np.allclose(r.values, 1.0) and r.solution is not None
    for spec in (Ones(), r):
        with pytest.raises(Refused, match="EM is not offered at a cut pricing"):
            require_data(spec, g, "EM")
    assert np.allclose(require_data(None, g, "EM").values, 1.0)


@pytest.mark.parametrize("bad", [[1.0, 0.0], [1.0, -2.0], [1.0, np.nan], [1.0], {("S", 0): 1.0}])
def test_fixed_charge_must_be_positive_and_complete(bad):
    with pytest.raises(GrammarError):
        resolve(bad, Grammar.from_text('S -> S S | "a"'))


class TokenCount(DataCharge):
    """Test family: the number of tokens, which is zero on an empty production (it fails the positivity condition)."""

    def of(self, content):
        return float(len(content.tokens))


def test_check_family():
    battery = [make() for make in BATTERY]
    assert check_family(StepCharge(), battery).ok
    report = check_family(TokenCount(), battery)
    assert not report.ok and report.failures


@pytest.mark.parametrize("bad", ["step", b"x", 3.0, object()])
def test_a_charge_of_the_wrong_kind_is_a_type_error(bad):
    with pytest.raises(WrongType, match="charge must be a ChargeFamily, an array or a mapping"):
        resolve(bad, costs())


def test_a_family_class_instead_of_an_instance_is_named():
    with pytest.raises(TypeError, match=r"StepCharge\(\)"):
        costs().price(charge=StepCharge)


class Spy(DataCharge):
    """Records what `of` receives."""

    def __init__(self):
        self.seen = []

    def of(self, content):
        self.seen.append(content)
        return 1.0


def test_data_charge_sees_the_content_only():
    """`of` receives tokens, cost, label and number of references, never a rule name, index or reference."""
    spy = Spy()
    spy.evaluate(Grammar({"S": [[Ref("S"), "+", Ref("T")], (["a"], {"cost": 2.0, "label": "x"})],
                          "T": [["t"]]}))
    assert spy.seen[0] == ProductionContent(("+",), 0.0, None, 2)
    assert spy.seen[1] == ProductionContent(("a",), 2.0, "x", 0)
    assert not hasattr(spy.seen[0], "rule") and not hasattr(spy.seen[0], "refs")


class ByName(ComponentCharge):
    """t9: a component charge that reads rule names; not naming invariant."""

    def of_component(self, grammar, component, below):
        prods = np.flatnonzero(np.isin(grammar.prod_rule, component))
        return np.array([1.0 + len(grammar.productions[p].rule) for p in prods])


class RuleCount(ComponentCharge):
    """A component charge that reads the size of the whole grammar; not merge invariant."""

    def of_component(self, grammar, component, below):
        return np.full(int(np.isin(grammar.prod_rule, component).sum()), float(len(grammar.rules)))


class BelowMean(ComponentCharge):
    """1 + the mean solved charge of the rules each production references below its component."""

    def of_component(self, grammar, component, below):
        out = []
        for p in np.flatnonzero(np.isin(grammar.prod_rule, component)):
            refs = [s for s in np.flatnonzero(grammar.C[p]) if s not in component]
            out.append(1.0 + (np.mean(below.solved_charge[refs]) if refs else 0.0))
        return np.array(out)


def test_check_family_tests_naming_and_merge_invariance():
    """The invariance clauses of I.D4 are checked, not assumed, for a component charge."""
    battery = [make() for make in BATTERY]
    for family in (StepCharge(), UnitCharge(), BelowMean()):
        report = check_family(family, battery)
        assert report.ok, report.failures
        assert report.merges_tested >= 5
    by_name = check_family(ByName(), battery)
    assert any(f.startswith("naming:") for f in by_name.failures)
    count = check_family(RuleCount(), battery)
    assert any(f.startswith("merge:") for f in count.failures)
    assert not any(f.startswith("naming:") for f in count.failures)


class ComponentCount(ComponentCharge):
    """1 + the number of components of the WHOLE grammar: naming and merge invariant (a merge fusing no
    components keeps the count), but not local (I.D4): a component's charge reads rules it cannot reach."""

    def of_component(self, grammar, component, below):
        return np.full(int(np.isin(grammar.prod_rule, component).sum()), 1.0 + len(grammar.condensation))


def test_check_family_tests_locality():
    """I.D4, I.8(b), (d): "a family proves locality and merge invariance at registration, beside its positivity condition".
    A family reading the whole grammar fails the locality check (a new start above and an unrelated sibling
    component change its charge below) and only that one; local families pass it on every grammar."""
    battery = [make() for make in BATTERY]
    count = check_family(ComponentCount(), battery)
    assert count.localities_tested == len(battery)
    assert any(f.startswith("locality:") for f in count.failures)
    assert not any(f.startswith(("naming:", "merge:", "positivity condition:")) for f in count.failures)
    for family in (StepCharge(), UnitCharge(), BelowMean()):
        report = check_family(family, battery)
        assert report.ok and report.localities_tested == len(battery)
    rule_count = check_family(RuleCount(), battery)
    assert any(f.startswith("locality:") for f in rule_count.failures)


def test_isomorphic_grammars_price_alike_under_a_data_charge():
    class Tokens(DataCharge):
        def of(self, content):
            return 1.0 + len(content.tokens) + content.ref_count

    g1 = Grammar({"S": [[Ref("A"), Ref("A")], ["a"]], "A": [["b"], [Ref("S")]]})
    g2 = Grammar({"S": [[Ref("Bee"), Ref("Bee")], ["a"]], "Bee": [["b"], [Ref("S")]]})
    assert np.allclose(g1.price(charge=Tokens()).probabilities.array,
                       g2.price(charge=Tokens()).probabilities.array)


class Spy2(ComponentCharge):
    def __init__(self):
        self.seen = {}

    def of_component(self, grammar, component, below):
        names = tuple(grammar.rules[k] for k in component)
        known = tuple(grammar.rules[k] for k in np.flatnonzero(~np.isnan(below.solved_charge)))
        assert known == tuple(grammar.rules[k] for k in below.rules)
        assert np.all(np.isnan(below.charge) == ~np.isin(np.arange(len(grammar.productions)),
                                                         below.productions))
        self.seen[names] = known
        return np.ones(int(np.isin(grammar.prod_rule, component).sum()))


def test_pricing_below_is_the_sub_skeleton_strictly_below():
    """A component sees only the rules it reaches outside itself."""
    spy = Spy2()
    Grammar({"S": [[Ref("X"), Ref("Y")]], "X": [["x"], [Ref("X"), "x"]],
             "Y": [["y"], ["y", Ref("Y")]]}).price(charge=spy)
    assert spy.seen == {("X",): (), ("Y",): (), ("S",): ("X", "Y")}
    spy = Spy2()
    chain().price(charge=spy)
    assert spy.seen == {("D",): (), ("T",): ("D",), ("S",): ("T", "D")}
