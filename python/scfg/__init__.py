"""scfg — stochastic context-free grammars priced in charges and shares.

A grammar is turned into a stochastic grammar by pricing: a positive charge on every production, the
solved charges `Γ̄`, the fixed point of the charged operator (I.D7, I.10), a share vector
apportioning each rule's solved charge, and the probabilities `P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p))`
read off at the end as output (I.D8). See docs/GUIDE.md for the manual and ARCHITECTURE.md for the map.

Start here:

    g = scfg.Grammar.from_text('expr -> expr "+" term | term\\nterm -> "x" | "(" expr ")"')
    p = g.price()                      # a PricedGrammar; print(p) shows every production (rule, i)
    p.sample(5, seed=1)                # derivations
    scfg.Sweep(g, budget=0.05)         # ever larger, ever more varied derivations
    p.entropy(), p.divergence(q)       # measurements (all of them: scfg.measure)
    p.mask(("term", 1)).undo()         # structure changes return a Change (.priced, .undo())
    scfg.estimate(g, corpus)           # fit shares to derivations; an Estimate (.priced)

The names below are loaded on first use (`import scfg` is cheap); `from scfg import X`, `dir(scfg)`
and `help(scfg)` work as usual, and `from scfg import *` brings every name but `enumerate`, which would hide
Python's own. `scfg.estimate(...)` and `scfg.enumerate(...)` are functions; what they are not enough for is in the
subpackages and modules, each with its own `help`:

- measure and draw: `scfg.measure`, `scfg.sweep`, `scfg.bases`, `scfg.enumeration`, `scfg.counting`, `scfg.flat`;
- fit and tune: `scfg.estimation`, `scfg.moves`, `scfg.target`, `scfg.parse_by_theorem`;
- change the grammar: `scfg.structure`;
- read a law of your own: `scfg.phases`, `scfg.dial`, `scfg.domain`;
- charges that read the pricing below: `scfg.families`, `scfg.cut`;
- countable grammars and recursive programs: `scfg.countable`, `scfg.recursive`.
"""

from __future__ import annotations

import importlib as _importlib

__version__ = "0.1.0"

# name -> the module (below `scfg`) that defines it, grouped by layer
_HOME = {
    # errors
    "GrammarError": "errors", "InvalidArgument": "errors", "NotProductive": "errors",
    "OutOfRange": "errors", "Refused": "errors", "ScfgError": "errors", "SolveFailed": "errors",
    "UnknownName": "errors", "WrongType": "errors", "Undecided": "errors",
    "Unrepresentable": "errors", "NotFormed": "errors", "StallWarning": "errors",
    # L0 core: grammars, charges, pricing, import, drawing
    "Grammar": "grammar", "NamedArray": "grammar", "Production": "grammar",
    "ProductionContent": "grammar", "ProductionMap": "grammar", "Ref": "grammar",
    "ChargeFamily": "charge", "ComponentCharge": "charge", "DataCharge": "charge",
    "StepCharge": "charge", "UnitCharge": "charge", "check_family": "positivity_condition",
    "SolveResult": "solve", "Certificate": "priced", "PricedGrammar": "priced", "RowEnclosure": "bracket",
    "ImportReport": "chart", "RecastReport": "size_tilted", "TargetMove": "size_tilted", "recast": "size_tilted", "Derivation": "derivation", "Drawer": "draw",
    # L1 the sweep, its bases, enumeration
    "Base": "bases", "FlatBase": "bases", "StallGuard": "bases", "stall_guard": "bases", "UnitBase": "bases", "DiversityBase": "bases",
    "Automaton": "structure", "NodeCounter": "structure",
    "TokenAutomaton": "structure", "YieldAutomaton": "structure", "span_form": "structure", "SpanForm": "structure",
    "Stage": "sweep", "Sweep": "sweep", "EnumerationSweep": "sweep",
    "Canonical": "enumeration", "enumerate": "enumeration",
    # L3 safe moves, estimation, targets
    "escort": "moves", "geometric_mix": "moves", "mix": "moves", "shrink": "moves", "temper": "moves",
    "Corpus": "estimation", "Estimate": "estimation", "PlugIn": "estimation", "Pooled": "estimation",
    "ShareEstimator": "estimation", "WithPrior": "estimation", "em": "estimation",
    "estimate": "estimation",
    "ChargeTargets": "target", "ClosestLaw": "target", "Condition": "target", "Expect": "target",
    "DualityGap": "target", "RefusedConditions": "target", "count_conditions": "target", "duality_gap": "target",
    "solved_charge_targets": "target", "from_expected_counts": "target",
    "linear_objective": "target", "LinearObjectiveReading": "target",
    # L4 structure changes and the share policies
    "Change": "structure", "SharePolicy": "structure", "StructureChange": "structure",
    "Keep": "structure", "Law": "structure", "Equal": "structure", "Given": "structure",
    "compose": "structure.union", "union": "structure.union", "product": "structure.product",
    # L5 the extension: a charge that reads the pricing below (Chapter 6)
    "DiversityCharge": "families",
    "from_frequencies": "target",
    # parsing by theorem: the span form, k-best, surprisal, prefixes, the counting bridge (VII.54, VII.55)
    "k_best_parses": "parse_by_theorem", "surprisal": "parse_by_theorem", "perplexity": "parse_by_theorem",
    "recognised": "parse_by_theorem", "viable": "parse_by_theorem", "next_token_odds": "parse_by_theorem",
    "completions": "parse_by_theorem", "sentence_counts": "parse_by_theorem",
    "order_one_gap": "sweep.cost", "size_tilt": "moves.laws",  # V.24(k), I.37
    "Weighting": "structure",
    "tune": "moves",
    # the natural domain of a table of log-weights (II.53)
    "as_line": "domain", "line_exit": "domain", "slice_tilt": "domain",
    # countable grammars from a finite description (keys IX.*): the ends of the solved charge, the rule cut, the folds
    "CountableGrammar": "countable", "CountableLaw": "countable", "InfiniteRow": "countable",
    # recursive programs at finitely many vertices (IX.D37): the skeletons, the pricing, the program's own rows
    "RecursiveChain": "recursive",
}

# the subpackages and modules a caller reaches as attributes (`scfg.measure.entropy`)
_MODULES = (
    "measure", "structure", "parse_by_theorem", "sweep", "target", "moves", "estimation", "enumeration", "families",
    "cut", "flat", "counting", "bases", "chart", "charge", "graph", "errors", "bracket", "dial", "phases", "domain",
    "countable", "recursive",
    # the solver and its certificates
    "certificate", "certify", "linear", "named", "operator", "priced", "solve", "solve_calculus", "systems",
)

# what `from scfg import *` brings: not `enumerate`, which would replace Python's own in the caller's module
__all__ = [name for name in _HOME if name != "enumerate"] + ["measure", "target", "cut", "families"]


def __getattr__(name: str):
    """Load a public name (or a subpackage) on first use (PEP 562)."""
    home = _HOME.get(name)
    if home is not None:
        value = getattr(_importlib.import_module(f"{__name__}.{home}"), name)
    elif name in _MODULES:
        value = _importlib.import_module(f"{__name__}.{name}")
    else:
        raise AttributeError(f"module 'scfg' has no attribute {name!r}")
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted((set(globals()) | set(_HOME) | set(_MODULES)) - {"annotations"})

