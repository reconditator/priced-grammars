"""The import rule of ARCHITECTURE §3: module-level imports inside `scfg` run downward only.

Every module of the package, subpackages included, has a rank; a module may import, at module
level, only modules of a strictly lower rank. Imports inside functions (the thin delegating
methods, e.g. `Grammar.price`) are allowed to reach upward and are not checked. A module is named
by its dotted path below `scfg` (`sweep.ramp`; a package's `__init__` as `sweep.__init__`).

`LAYER` lists the modules by the layers of ARCHITECTURE §6 (L0 to L5, in order); the number of each
is its rank in the import order (the size of its longest chain of module-level imports), not its
layer: a module of a higher layer may sit at a lower rank when it imports little (`families.diversity`).
"""

import ast
import pathlib

import pytest

PACKAGE = pathlib.Path(__file__).resolve().parent.parent / "scfg"

LAYER = {
    # L0 core: grammars, charges, the systems engine, pricing, the chart, drawing (the facade `draw`)
    "_frozen": 0,
    "errors": 0,
    "graph": 0,
    "certify": 1,
    "linear": 2,
    "production": 0,
    "logsolve": 3,
    "maps": 1,
    "polycert": 3,
    "operator": 3,
    "grammar": 2,
    "charge": 3,
    "derivation": 3,
    "parse": 3,
    "systems": 4,
    "finishing": 5,
    "dial": 4,
    "phases": 6,
    "countable": 5,
    "recursive": 7,
    "named": 5,
    "size_tilted": 5,
    "solve": 5,
    "solve_bracket": 4,
    "solve_calculus": 4,
    "bracket": 5,
    "positivity_condition": 4,
    "certificate": 6,
    "chart": 6,
    "priced": 7,
    "draw": 7,
    "draw_conditioning": 2,
    "draw_readings": 4,
    "sample": 8,
    "cut": 8,
    "domain": 9,
    "domain_point": 6,
    "domain_line": 8,
    # L1 the sweep: size tables, the flat law, bases, the automaton product, the sweep, enumeration
    "sweep.root": 0,
    "sweep.clock": 9,
    "sweep.family": 1,
    "sweep.kappa": 1,
    "sweep.finite": 3,
    "sweep.certificate": 2,
    "structure.automaton": 3,
    "counting.size_strata": 5,
    "counting.sums": 5,
    "enumeration.lazy": 4,
    "structure.automaton_product": 4,
    "structure.state_masses": 5,
    "structure.yield_automaton": 6,
    "counting.tail": 6,
    "counting.tables": 7,
    "counting.blocks": 3,
    "counting.__init__": 8,
    "flat": 9,
    "sweep.staleness": 9,
    "bases": 10,
    "enumeration.canonical": 10,
    "sweep.ramp": 10,
    "sweep.topdown": 10,
    "enumeration.kbest": 11,
    "sweep.frontier": 11,
    "sweep.inputs": 11,
    "enumeration.__init__": 12,
    "sweep.counter": 14,
    "sweep.sweep": 15,
    "sweep.enumeration": 13,
    "sweep.cost": 9,
    "sweep.__init__": 16,
    "sweep.laps.collision": 9,
    "sweep.laps.forced_skeleton": 9,
    "sweep.laps.forced_constants": 10,
    "sweep.laps.forced_one_law": 10,
    "sweep.laps.forced_pairs": 10,
    "sweep.laps.forced_powered": 10,
    "sweep.laps.forced_law": 11,
    "sweep.laps.forced": 12,
    "sweep.laps.head": 12,
    "sweep.laps.laps": 14,
    "sweep.laps.__init__": 15,
    # L2 measure
    "measure.siblings": 6,
    "measure.common": 5,
    "measure.counting_function": 6,
    "measure.radii": 6,
    "measure.spans": 6,
    "measure.counting_sequence": 7,
    "measure.moments": 6,
    "measure.visitation": 6,
    "measure.stage_certificate": 6,
    "measure.divergence": 7,
    "measure.entropy": 7,
    "measure.inference": 7,
    "measure.maxent_radius": 6,
    "measure.maxent": 8,
    "measure.crossread": 8,
    "measure.powered": 8,
    "measure.coverage": 6,
    "measure.images": 8,
    "measure.spine": 7,
    "measure.strings": 8,
    "measure.fringe": 7,
    "measure.chains": 7,
    "measure.normal_bound": 7,
    "measure.image_laws": 6,
    "measure.__init__": 9,
    # L3 moves, estimation, targets
    "target.expect": 1,
    "target.linear_objective": 4,
    "target.problem": 1,
    "target.certificate": 3,
    "estimation.corpus": 4,
    "target.newton": 6,
    "estimation.sharemap": 7,
    "target.charges": 10,
    "target.uses": 7,
    "estimation.corners": 8,
    "estimation.enclosure": 9,
    "estimation.decision": 10,
    "moves.inputs": 3,
    "moves.frame": 8,
    "moves.gradient": 9,
    "moves.likelihood": 10,
    "moves.laws": 9,
    "target.closest": 9,
    "target.counts": 9,
    "estimation.asymptotics": 10,
    "estimation.estimators": 11,
    "moves.ceiling": 9,
    "moves.mixing": 10,
    "moves.softmax": 9,
    "moves.tune": 10,
    "target.__init__": 11,
    "moves.__init__": 11,
    "estimation.front": 12,
    "estimation.em": 13,
    "estimation.em_extended": 14,
    "estimation.split_merge": 14,
    "estimation.__init__": 15,
    # L4 structure changes
    "structure.policy": 8,
    "structure.change": 9,
    "structure.emphasis": 8,
    "structure.derivation_maps": 4,
    "structure.inline": 10,
    "structure.mask": 10,
    "structure.merge": 10,
    "structure.reinstate": 10,
    "structure.union": 10,
    "structure.automaton_draw": 9,
    "structure.constrain": 11,
    "structure.duplicate": 11,
    "structure.factor": 11,
    "structure.group": 11,
    "structure.lift": 11,
    "structure.product": 11,
    "structure.depth": 12,
    "structure.span_form": 12,
    "structure.refinement": 12,
    "structure.yield_cycles": 8,
    "structure.weighting": 10,
    "structure.weighting_machine": 9,
    "structure.primitives": 11,
    "structure.__init__": 13,
    # L5 the extension
    "families.diversity_certified": 5,
    "families.diversity": 8,
    "families.__init__": 9,
    # the package
    "parse_by_theorem": 14,
    "__init__": 99,
}


def module_name(path: pathlib.Path) -> str:
    return ".".join(path.relative_to(PACKAGE).with_suffix("").parts)


def module_level_imports(path: pathlib.Path):
    """The package-relative dotted names a module imports at module level."""
    name = module_name(path)
    package = name.split(".")[:-1]  # the package the module lives in
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in tree.body:
        if not (isinstance(node, ast.ImportFrom) and node.level >= 1):
            continue
        base = package[: len(package) - (node.level - 1)]
        if node.module:
            head = ".".join(base + node.module.split("."))
            for alias in node.names:  # `from ..measure import common` names a submodule
                yield f"{head}.{alias.name}" if f"{head}.{alias.name}" in LAYER else head
        else:
            for alias in node.names:
                yield ".".join(base + [alias.name])


def resolve(target: str) -> str:
    """A package imported as a whole (`from .. import structure`) means its `__init__`."""
    return target if target in LAYER else f"{target}.__init__"


MODULES = sorted(p for p in PACKAGE.rglob("*.py") if "__pycache__" not in p.parts)


def test_every_module_has_a_layer():
    missing = [module_name(p) for p in MODULES if module_name(p) not in LAYER]
    assert not missing, f"modules without a layer: {missing}"
    stale = [name for name in LAYER if not (PACKAGE / (name.replace(".", "/") + ".py")).exists()]
    assert not stale, f"layers of modules that no longer exist: {stale}"


@pytest.mark.parametrize("path", MODULES, ids=module_name)
def test_imports_run_downward(path):
    name = module_name(path)
    for target in module_level_imports(path):
        target = resolve(target)
        assert target in LAYER, f"{name} imports {target}, which has no layer"
        assert LAYER[target] < LAYER[name], f"{name} imports {target} at module level"
