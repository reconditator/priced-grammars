"""MEASURE: quantities of the law a priced grammar generates; nothing is changed.

Every measurement is a plain function of a priced grammar (and, for a comparison, a second one or a
second charge), computed from the pricing coordinates `(m, Γ̄, Γ̄(·))`; no probability is an input. Each
module says which statements of Chapters 4 and 9 it implements and what it leaves out.

| module | measures |
|---|---|
| `visitation` | visits to each rule and production, expected size (G3); their enclosures from the solve's bracket; the one visitation at any proper law, the pointed and uniform-node label laws, `M^k` (II.41, II.42, I.40, G99) |
| `moments` | mean, variance, covariance, cumulants and their sources (every order) of a statistic; row variance (G12) |
| `entropy` | row and derivation entropy, diversity, surprisal, Rényi rows; the row family of the solved charges (G13, II.14) |
| `powered` | powered system, Rényi diversities and their logarithms, collision probability, cross collision mass, coinciding pairs (G13, G14) |
| `counting_sequence` | pressure of the counting sequence (graded), discovery exponent, divergence criterion, equipartition interval (G13, G15, G16, G73); the counting function, the discovery bounds, component radii, pressures, spans and dominance, the entropy `h`, the stay-bound floor, the pressure enclosure (II.17–II.22, II.D12, II.D23, II.46, III.22(c), V.15) |
| `divergence` | divergence of two pricings, surprisal shift, Rényi divergences (G61) |
| `crossread` | cross expected charges and shares, residual, exchange rate, cross-entropy (G62, G74) |
| `inference` | charge inference: the candidate charge, `Γ̄*` and the certificate of emptiness (G70) |
| `maxent` | the law of greatest entropy at a fixed expected charge, read into shares (G81); at a whole-grammar radius target, on its support (II.37(f)) |
| `siblings` | sibling mutual information of a weighted corpus of derivations (G71) |
| `stage_certificate` | the stage certificate `cert_Q(x)` on the widening grid, from the bracket's row bounds, rounded to the safe side (G24, V.19) |
| `spine` | the spine of charge-pointing: kernel, killing, occupation, stopping law, depth, trajectories, charge-pointed draws (G3, II.51, II.52) |
| `coverage` | avoidance masses, the chance of using a production, the covering time (G100, II.50) |
| `images` | distinct images, image powered sums, fibres, image size strata of a size-keeping map (G103, II.54) |
| `chains` | the bottleneck charge and its bounds on the solved charge and the rows (II.D26, II.60, G4); the tail of the dearest chain of calls, read off the pricing or a caller's law (I.56, G99) |
| `fringe` | the fringe decomposition: a subtree statistic summed over the nodes of a rule (II.4) |
| `normal_bound` | the Kolmogorov distance of a corpus total to the normal law, bounded from the pricing's cumulants before any draw (VI.46, G40) |
| `image_laws` | the image law of a pricing under an automaton, and the closest law with a given image law or one event in an interval (VII.D34, VII.60, G95) |

**What `charge=None` and `grading=None` mean, by function family.**
- Statistics read from a priced grammar (`statistic_mean`, `statistic_variance`, `cumulant`, ...: the
  `statistic` argument): `None` is the priced grammar's own charge `γ`, the accumulated charge.
- `entropy_rate(p, charge=None)`: `None` is the priced grammar's own charge.
- Second accountings (`cross_read`, `accumulated`, `exchange_rate`): the charge is required; `None`
  is refused. These take a charge; none takes a grading.
- Gradings (`pressure(p, beta, grading=...)`): `"node"` (the default) is `B ≡ 1`, the size; `None`
  is the step charge `1 + cost`; else a data charge.
- Unpriced grammars (`max_entropy(g, c, charge=None)`): `None` is the step charge `1 + cost`.

**Enclosures.** The functions ending in `_bracket` return `(lower, upper)` around the value for the EXACT
pricing output, read from the solve's checked bracket of the solved charges, through the row bounds
it gives (`scfg.bracket`, II.44): `visits_bracket`, `expected_size_bracket`, `statistic_mean_bracket`,
`statistic_variance_bracket`, `statistic_covariance_bracket`, `entropy_bracket`, `divergence_bracket`
(either law bracketed), `accumulated_bracket`. So are the ends of the pressure readings
(`equipartition_interval`, `component_pressures`, `dominant_component`, `legendre_entropy_interval`), of
`discovery_bounds`, and of the brackets of `string_entropy` and `string_divergence`. A check the floats cannot make raises `Undecided`.

**Two divergences.** `divergence_criterion` (G16, `counting_sequence`) is the pricing's own test on the
discovery exponent, `ρ(M_β|C) = 1` per cyclic component, one pricing. `divergence` (G61,
`divergence`) is the Kullback-Leibler divergence between two pricings on one skeleton; the
`divergence_order` of two pricings is a different quantity from the `divergence_criterion` orders.

**What a function takes.** Where a function takes a priced grammar it also takes a record that carries one
(a structure `Change`, an `Estimate`, a `ClosestLaw`, ...), and reads its `.priced`; another kind of argument
is refused with `WrongType`.
"""

from __future__ import annotations

import inspect

from ..priced import takes_pricings
from .chains import (
    Bottleneck,
    BottleneckBounds,
    DearestChain,
    bottleneck_bounds,
    bottleneck_charge,
    chain_rate,
    dearest_chain,
    discounted_mean_matrix,
    law_chain,
    shallow_node_bound,
)
from .counting_sequence import (
    DiscoveryBounds,
    DivergenceCriterion,
    DominantComponents,
    EquipartitionInterval,
    LawSupport,
    LegendreEntropyInterval,
    PressureEnclosure,
    StayBound,
    component_pressures,
    component_radii,
    component_spans,
    counting_function,
    critical_order,
    discovery_bounds,
    discovery_exponent,
    divergence_criterion,
    dominant_component,
    equipartition_interval,
    law_discovery_exponent,
    law_left_intercept,
    law_pressure,
    law_pressure_bracket,
    law_support,
    legendre_entropy_interval,
    occupied_residues,
    pressure,
    pressure_bounds,
    stay_exponent_bound,
)
from .coverage import avoidance_mass, avoidance_masses, covering_time, use_probability
from .crossread import (
    CrossReading,
    accumulated,
    accumulated_bracket,
    code_length_charge,
    cross_entropy,
    cross_read,
    entropy_rate,
    exchange_rate,
)
from .divergence import (
    divergence,
    divergence_bracket,
    divergence_order,
    divergence_order_bound,
    renyi_divergence,
    row_divergence,
    surprisal_shift,
    surprisal_shift_variance,
    two_law_powered_sums,
)
from .entropy import (
    RowFamily,
    RowShareDivergences,
    derivation_probability,
    diversity,
    entropy,
    entropy_bracket,
    entropy_ledger,
    power_mean,
    renyi_row_entropy,
    row_entropy,
    row_family,
    row_member_divergence,
    row_power_sum,
    row_share_divergences,
    row_share_renyi,
    surprisal,
    varentropy,
)
from .fringe import Fringe, fringe
from .image_laws import ClosestImageLaw, closest_image_law, closest_in_interval, image_law
from .images import (
    FibreProfile,
    ImagePoweredSum,
    ImagePressure,
    distinct_bound,
    distinct_images,
    fibre_bound,
    image_exponent_ceiling,
    image_powered_sum,
    image_pressure,
)
from .inference import ChargeInference, candidate_charge, infer_charge
from .maxent import MaxEntropyAtRadius, MaxEntropyLaw, max_entropy, max_entropy_at_radius
from .moments import (
    charge_mean,
    charge_variance,
    cumulant,
    cumulant_source,
    row_variance,
    statistic_covariance,
    statistic_covariance_bracket,
    statistic_mean,
    statistic_mean_bracket,
    statistic_variance,
    statistic_variance_bracket,
)
from .normal_bound import BERRY_ESSEEN, NormalBound, normal_bound, normal_distance_bound
from .powered import (
    coinciding_pairs_variance,
    collision_probability,
    cross_collision,
    cross_collision_bracket,
    expected_coinciding_pairs,
    log_renyi_diversity,
    powered_matrix,
    powered_sums,
    renyi_diversity,
)
from .siblings import sibling_mutual_information
from .spine import (
    PointedDerivation,
    PointedMean,
    SpineKernel,
    StoppingLaw,
    depth_law,
    draw_charge_pointed,
    mean_depth,
    occupation,
    pointed_mean,
    root_choice,
    spine_kernel,
    stopping_law,
    trajectory_probability,
)
from .stage_certificate import StageCertificate, WideningGrid, stage_certificate
from .strings import (
    AmbiguityCheck,
    StringDivergence,
    StringEntropy,
    StringLawCheck,
    ambiguous_upto,
    posteriors_agree,
    same_string_law,
    string_divergence,
    string_entropy,
    word_mass,
)
from .visitation import (
    LawVisits,
    expected_size,
    expected_size_bracket,
    generation_counts,
    law_visits,
    pointed_label_law,
    production_visits,
    uniform_node_label_law,
    visits,
    visits_bracket,
)

__all__ = [
    "AmbiguityCheck",
    "BERRY_ESSEEN",
    "Bottleneck",
    "BottleneckBounds",
    "ChargeInference",
    "ClosestImageLaw",
    "CrossReading",
    "DearestChain",
    "DiscoveryBounds",
    "DivergenceCriterion",
    "DominantComponents",
    "EquipartitionInterval",
    "FibreProfile",
    "Fringe",
    "ImagePoweredSum",
    "ImagePressure",
    "LawSupport",
    "LawVisits",
    "LegendreEntropyInterval",
    "MaxEntropyAtRadius",
    "MaxEntropyLaw",
    "NormalBound",
    "PointedDerivation",
    "PointedMean",
    "PressureEnclosure",
    "RowFamily",
    "RowShareDivergences",
    "SpineKernel",
    "StageCertificate",
    "StayBound",
    "StoppingLaw",
    "StringDivergence",
    "StringEntropy",
    "StringLawCheck",
    "WideningGrid",
    "accumulated",
    "accumulated_bracket",
    "ambiguous_upto",
    "avoidance_mass",
    "avoidance_masses",
    "bottleneck_bounds",
    "bottleneck_charge",
    "candidate_charge",
    "chain_rate",
    "charge_mean",
    "charge_variance",
    "closest_image_law",
    "closest_in_interval",
    "code_length_charge",
    "coinciding_pairs_variance",
    "collision_probability",
    "component_pressures",
    "component_radii",
    "component_spans",
    "counting_function",
    "covering_time",
    "critical_order",
    "cross_collision",
    "cross_collision_bracket",
    "cross_entropy",
    "cross_read",
    "cumulant",
    "cumulant_source",
    "dearest_chain",
    "depth_law",
    "derivation_probability",
    "discounted_mean_matrix",
    "discovery_bounds",
    "discovery_exponent",
    "distinct_bound",
    "distinct_images",
    "divergence",
    "divergence_bracket",
    "divergence_criterion",
    "divergence_order",
    "divergence_order_bound",
    "diversity",
    "dominant_component",
    "draw_charge_pointed",
    "entropy",
    "entropy_bracket",
    "entropy_ledger",
    "entropy_rate",
    "equipartition_interval",
    "exchange_rate",
    "expected_coinciding_pairs",
    "expected_size",
    "expected_size_bracket",
    "fibre_bound",
    "fringe",
    "generation_counts",
    "image_exponent_ceiling",
    "image_law",
    "image_powered_sum",
    "image_pressure",
    "infer_charge",
    "law_chain",
    "law_discovery_exponent",
    "law_left_intercept",
    "law_pressure",
    "law_pressure_bracket",
    "law_support",
    "law_visits",
    "legendre_entropy_interval",
    "log_renyi_diversity",
    "max_entropy",
    "max_entropy_at_radius",
    "mean_depth",
    "normal_bound",
    "normal_distance_bound",
    "occupation",
    "occupied_residues",
    "pointed_label_law",
    "pointed_mean",
    "posteriors_agree",
    "power_mean",
    "powered_matrix",
    "powered_sums",
    "pressure",
    "pressure_bounds",
    "production_visits",
    "renyi_divergence",
    "renyi_diversity",
    "renyi_row_entropy",
    "root_choice",
    "row_divergence",
    "row_entropy",
    "row_family",
    "row_member_divergence",
    "row_power_sum",
    "row_share_divergences",
    "row_share_renyi",
    "row_variance",
    "same_string_law",
    "shallow_node_bound",
    "sibling_mutual_information",
    "spine_kernel",
    "stage_certificate",
    "statistic_covariance",
    "statistic_covariance_bracket",
    "statistic_mean",
    "statistic_mean_bracket",
    "statistic_variance",
    "statistic_variance_bracket",
    "stay_exponent_bound",
    "stopping_law",
    "string_divergence",
    "string_entropy",
    "surprisal",
    "surprisal_shift",
    "surprisal_shift_variance",
    "trajectory_probability",
    "two_law_powered_sums",
    "uniform_node_label_law",
    "use_probability",
    "varentropy",
    "visits",
    "visits_bracket",
    "word_mass",
]

_EITHER = {  # the parameters that read a grammar or a pricing
    "ambiguous_upto": ("grammar",),
    "component_spans": ("source",),
    "occupied_residues": ("source",),
}

# every function here takes a record that carries a pricing for a priced grammar, and refuses another kind by name
for _name in __all__:
    if inspect.isfunction(globals()[_name]):
        globals()[_name] = takes_pricings(globals()[_name], _EITHER.get(_name, ()))
del _name
