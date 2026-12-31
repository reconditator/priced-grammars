"""Structure: the automaton interface and the CONSTRAIN product; the structure changes.

| module | contents |
|---|---|
| `automaton`, `automaton_product` | `Automaton`, `NodeCounter`, `HeightAutomaton`, `SizeWindow`, the fold automata (`FoldAutomaton`, `ProductionCounter`, `HeightWindow`, `Coverage`), `Complement`, `ProductAutomaton`, `ReadOn`, `read_on` (VII.D25); `subset_automaton`, `SubsetAutomaton` (VII.D10's determinisation); `ForbiddenChildren` (VII.D10's forbidden pairs, VII.25(g)); the one synchronised construction `synchronised_skeleton` (CONSTRAIN, the depth limits, PRODUCT; VII.D24); the bare product skeleton `product_skeleton`, `memory_estimate`, `require_room` |
| `change` | `StructureChange`, `Change`, `Chain`, `Steps`, `Skeleton`: the shared act and its result; the altered rules (`Change.altered`, `unaltered_rules`, VII.D23); re-exports the two below |
| `emphasis`, `derivation_maps` | the emphasis (`Change.emphasis`, `Emphasis`, `recharge_emphasis`, VII.D16); the derivation maps (`Change.forward` / `back`, `carry_corpus`, VII.D2(iii)) |
| `policy` | the share policies `SharePolicy`, `Keep`, `Law`, `Equal`, `Given`; `share_policy` reads `shares=` |
| `mask` | `Mask`, `Unmask`; the restriction to the productive part `Restrict` and `ReinstateRestriction` (VII.D8) |
| `merge` | `Merge`, `Unmerge`, `coarsest`, `tree_map` (VII.D6, VII.D21) |
| `duplicate` | `Duplicate`, `Split`, `Annotate`, `Forget`, `Occurrence` (VII.D4, VII.D5); `annotation_measure`, `AnnotationMeasure` (VII.3(d)); `forgotten_rows`, `copy_totals` (FORGET's agreement test) |
| `refinement` | `Refinement`: a refinement and its forgetting map, the uniform refinement, fibre totals, copies that agree (VI.D18) |
| `lift` | `Block`, `Lift`, `equal_share_radius` (`ρ(M)` at equal shares), `selection_radius` (the selection bound `ρ_sel`) (VII.D7, VII.40, VII.40′); `lift_divergence_bounds`, `LiftDivergence`, `segmentation_count` (VII.30); `expand`, `embed`, `expansion_neutral_emphasis` (VII.7(e), VII.D3(c)); `budget_ceiling`, `BudgetCeiling` (VII.40(b)) |
| `inline` | `Inline`, `Uninline`, `eliminate_units` (VII.D18, VII.41) |
| `factor`, `group` | `Factor`, `binarize` (VII.D15), `Group` (VII.D17) |
| `union` | `Union`, `Select`, `Compose`, `Cut` (VII.D9); the entries `union`, `compose`; the divergence cells of VII.28(d): `summand_divergence` (the union), `context_law`, `context_divergence`, `ContextDivergence` (the composition) |
| `product` | `GrammarProduct`, `Synchronisation`, `synchronisation_probability` (VII.D19); the entry `product` |
| `yield_automaton` | `TokenAutomaton` (`sentence`, `prefix`, `token_window`, `from_dfa`), `YieldAutomaton`, `YieldTables`: conditions on the words (VII.D29, VII.53) |
| `span_form` | `SpanForm`, `span_form`, `span_skeleton`, `crosses`: the span form of a sentence, marked constituents, the constituent table and the counting bridge (VII.D30, VII.55) |
| `constrain` | `Constrain`, `ReinstateConstraint`, `acceptance_probability`, `log_acceptance_probability`, `rejection_sampler`, `expected_rejection_cost` (VII.D10, VII.29) |
| `primitives` | the primitive steps `Add`, `Graft`, `Reroot` and a `Word` of them (VII.D2) |
| `depth` | `DepthLimit`, `ramped`, `exact_depth_limit` (VII.D14, VII.39) |
| `reinstate` | `Reinstate`: the inverse of a product, a constraint and a depth limit, from the record |
"""

from .automaton import (
    Automaton,
    Complement,
    Coverage,
    FoldAutomaton,
    ForbiddenChildren,
    HeightAutomaton,
    HeightWindow,
    NodeCounter,
    ProductAutomaton,
    ProductionCounter,
    ReadOn,
    SizeWindow,
    SubsetAutomaton,
    read_on,
    subset_automaton,
)
from .automaton_product import Product, Synchronised, memory_estimate, product_skeleton, synchronised_skeleton
from .change import Chain, Change, Skeleton, Steps, StructureChange
from .constrain import Constrain, acceptance_probability, expected_rejection_cost, rejection_sampler
from .depth import DepthLimit, exact_depth_limit, ramped
from .derivation_maps import carry_corpus
from .duplicate import (
    Annotate,
    AnnotationMeasure,
    Duplicate,
    Forget,
    Occurrence,
    Split,
    annotation_measure,
    copy_totals,
    forgotten_rows,
)
from .emphasis import Emphasis, recharge_emphasis
from .factor import Factor, binarize
from .group import Group
from .inline import Inline, Uninline, eliminate_units
from .lift import (
    Block,
    BudgetCeiling,
    Lift,
    LiftDivergence,
    budget_ceiling,
    embed,
    equal_share_radius,
    expand,
    expansion_neutral_emphasis,
    lift_divergence_bounds,
    segmentation_count,
    selection_radius,
)
from .mask import Mask, ReinstateRestriction, Restrict, Unmask
from .merge import Merge, Unmerge, coarsest, tree_map
from .policy import Equal, Given, Keep, Law, SharePolicy, share_policy
from .primitives import Add, Graft, Reroot, Word
from .product import GrammarProduct, Synchronisation, synchronisation_probability
from .refinement import Refinement
from .reinstate import Reinstate
from .span_form import SpanForm, span_form
from .union import Compose, ContextDivergence, Cut, Select, Union, context_divergence, context_law, summand_divergence
from .weighting import Weighting, WeightingProduct
from .yield_automaton import TokenAutomaton, YieldAutomaton, YieldTables
from .yield_cycles import nullable_rules, yield_neutral_cycles

__all__ = [
    # automaton
    "Automaton", "Complement", "Coverage", "FoldAutomaton", "ForbiddenChildren", "HeightAutomaton", "HeightWindow",
    "NodeCounter", "ProductAutomaton", "ProductionCounter", "ReadOn", "SizeWindow", "SubsetAutomaton", "read_on",
    "subset_automaton",
    # automaton_product
    "Product", "Synchronised", "memory_estimate", "product_skeleton", "synchronised_skeleton",
    # change
    "Chain", "Change", "Skeleton", "Steps", "StructureChange",
    # constrain
    "Constrain", "acceptance_probability", "expected_rejection_cost", "rejection_sampler",
    # depth
    "DepthLimit", "exact_depth_limit", "ramped",
    # derivation_maps
    "carry_corpus",
    # duplicate
    "Annotate", "AnnotationMeasure", "Duplicate", "Forget", "Occurrence", "Split", "annotation_measure",
    "copy_totals", "forgotten_rows",
    # emphasis
    "Emphasis", "recharge_emphasis",
    # factor
    "Factor", "binarize",
    # group
    "Group",
    # inline
    "Inline", "Uninline", "eliminate_units",
    # lift
    "Block", "BudgetCeiling", "Lift", "LiftDivergence", "budget_ceiling", "embed", "equal_share_radius", "expand",
    "expansion_neutral_emphasis", "lift_divergence_bounds", "segmentation_count", "selection_radius",
    # mask
    "Mask", "ReinstateRestriction", "Restrict", "Unmask",
    # merge
    "Merge", "Unmerge", "coarsest", "tree_map",
    # policy
    "Equal", "Given", "Keep", "Law", "SharePolicy", "share_policy",
    # primitives
    "Add", "Graft", "Reroot", "Word",
    # product
    "GrammarProduct", "Synchronisation", "synchronisation_probability",
    # refinement
    "Refinement",
    # reinstate
    "Reinstate",
    # span_form
    "SpanForm", "span_form",
    # union
    "Compose", "ContextDivergence", "Cut", "Select", "Union", "context_divergence", "context_law",
    "summand_divergence",
    # weighting
    "Weighting", "WeightingProduct",
    # yield_automaton
    "TokenAutomaton", "YieldAutomaton", "YieldTables",
    # yield_cycles
    "nullable_rules", "yield_neutral_cycles",
]
