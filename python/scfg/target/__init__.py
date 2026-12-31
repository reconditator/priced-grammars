"""TARGET: expected-count targets, solved-charge targets, count conditions.

Three ways to ask for a law by what its derivations do on average, each answered in pricing
coordinates — a share vector read off the chart and installed — or refused with a reason:

- `from_expected_counts(grammar, counts)`: the expected uses of every production are given; the priced
  grammar with exactly these uses is read in closed form, or refused naming the rule where flow is
  not conserved (G50, VI.24);
- `from_frequencies(grammar, f)`: the share of all nodes applying each production is given; checked for
  balance and a positive root mass `a_f`, then read as the expected counts `f/a_f` (expected size `1/a_f`), or
  refused naming the rule, or as the singular point `a_f = 0` (VI.24(e));
- `solved_charge_targets(grammar, targets)`: a solved charge per rule; a per-rule
  interval check with no solve, returning the attainable share vectors and members of them (G82, VI.29);
- `count_conditions(base, [Expect(...) <= ..., ...])`: linear conditions on the expected production uses from the
  start; the law closest to the base among all laws meeting them, read back as shares (a closed share vector on the
  peeled skeleton when the conditions force productions to zero), or a refusal, proved in exact arithmetic: one
  certificate of one number per condition and one per rule, or a chain of them, one per round of the peel (G88, VI.31,
  VI.32);
- `linear_objective(grammar, objective, conditions)`: a linear objective of the expected uses under count
  conditions — the linear program's value, an optimal vertex, the Slater point, and an anchored optimum when
  some law attains the value; a reading, nothing installed (`LinearObjectiveReading`, VI.41);
- `duality_gap(answer, base, conditions, multipliers)` (and `ClosestLaw.duality_gap()`): any share
  vector checked against the conditions at given multipliers, a bound on how much closer to the base
  any law meeting them can be (VI.31(h)).

## Implements
G50 (with VI.24(e)), G82, G88 (with VI.41, see each module).

## Scope
At a component-supplied charge (a cut pricing) expected-count targets, frequency targets, solved-charge
targets (the check, the slices, `member()` and the member closest to a base) and count conditions are
read by their cut arms (VI.24(f), VI.29 and VI.31(f) at `cut = true`, VI.31 by the cut arm, IV.20(d)).
"""

from .certificate import Certificate, RefusedConditions
from .charges import ChargeTargets, RuleSlice, expected_size_target, solved_charge_targets
from .closest import ClosestLaw, DualityGap, count_conditions, duality_gap
from .counts import from_expected_counts, from_frequencies
from .expect import Condition, Expect
from .linear_objective import LinearObjectiveReading, linear_objective

__all__ = [
    "Certificate",
    "ChargeTargets",
    "ClosestLaw",
    "Condition",
    "DualityGap",
    "Expect",
    "LinearObjectiveReading",
    "RefusedConditions",
    "RuleSlice",
    "count_conditions",
    "duality_gap",
    "expected_size_target",
    "from_expected_counts",
    "from_frequencies",
    "linear_objective",
    "solved_charge_targets",
]

# every function here takes a record that carries a pricing (a `Change`, an `Estimate`, ...) wherever it takes a
# `PricedGrammar`, and refuses another kind by name
from ..priced import takes_pricings as _takes_pricings

_EITHER = {"count_conditions": ("base",), "linear_objective": ("grammar",)}  # read a grammar or a pricing

for _name in __all__:
    if callable(globals()[_name]) and not isinstance(globals()[_name], type):
        globals()[_name] = _takes_pricings(globals()[_name], _EITHER.get(_name, ()))
del _name
