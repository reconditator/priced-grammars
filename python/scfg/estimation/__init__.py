"""ESTIMATE (Chapter 10): fit shares to a corpus; a prior read as counts; EM in shares.

The caller's front is the function `scfg.estimate(grammar, corpus, estimator=PlugIn())`, which
returns an `Estimate`; this package is `scfg.estimation` (`from scfg.estimation import em, decide`;
the estimators are also exported from `scfg` itself).

| module | contents |
|---|---|
| `corpus` | `Corpus`, `Counts`, `counts`: production counts and pooled subtree charge (VI.D1, VI.D2) |
| `sharemap` | `count_system`, `share_map`: the share map at counts (VI.D3, VI.D4) |
| `estimators` | `ShareEstimator`, `PlugIn`, `Pooled`, `WithPrior`, `PseudoShares`; `fisher_information`, `limit_covariance` (G38, G40, G41, G87) |
| `asymptotics` | `FisherInformation`, `LimitCovariance`, `fisher_information`, `limit_covariance` (G40, G41; re-exported by `estimators`) |
| `front` | `Estimate`, `install`, `estimate`: the mask and the one-call front |
| `decision` | `decide`, `Decision`, `Box`, `visit_box`: certified decisions on an environment; `corner_operators`, `share_enclosure`: VI.12's corner transfer (G43) |
| `corners` | `Box`, `visit_box` and the corner operators over the box (VI.D12, VI.11, VI.12; re-exported by `decision`) |
| `enclosure` | `share_enclosure`: the share enclosure (VI.12, last clause; re-exported by `decision`) |
| `em` | `em_round`, `em`, `local_round` (the local variant, VI.9(e)(iii)), `complete_counts`, the count functions `CountFunction`, `OriginalSkeletonCounts`: EM in shares (G86) |
| `em_extended` | `map_round`, `map_em`, `map_row_bound`: the MAP round; `expected_fit` (`Q_m`), `offer`, `offer_mixture`, `offer_partial` (the partial round in shares), `generalised_em`: rounds offered with the check (G97) |
| `split_merge` | `refined_shares`, `fibre_counts` (`FibreCounts`), `merge_back`, `merge_back_from_data`, `mixture_merge` (`MergeReport`, `RefinedShares`): split–merge training in shares (G97; VI.35) |
"""

from .corpus import (
    Corpus,
    Counts,
    counts,
)
from .decision import (
    Box,
    CornerOperators,
    Decision,
    corner_operators,
    decide,
    share_enclosure,
    visit_box,
)
from .em import (
    CountFunction,
    EMRun,
    OriginalSkeletonCounts,
    complete_counts,
    em,
    em_round,
    local_round,
)
from .em_extended import (
    ExpectedFit,
    GeneralisedRun,
    MAPRun,
    Offer,
    expected_fit,
    generalised_em,
    map_em,
    map_round,
    map_row_bound,
    offer,
    offer_mixture,
    offer_partial,
)
from .estimators import (
    FisherInformation,
    LimitCovariance,
    PlugIn,
    Pooled,
    PseudoShares,
    ShareEstimator,
    WithPrior,
    fisher_information,
    limit_covariance,
    prior_counts,
)
from .front import (
    Estimate,
    estimate,
    install,
)
from .sharemap import (
    count_system,
    share_map,
)
from .split_merge import (
    FibreCounts,
    MergeReport,
    RefinedShares,
    fibre_counts,
    merge_back,
    merge_back_from_data,
    mixture_merge,
    refined_shares,
)

__all__ = [
    "Box",
    "CornerOperators",
    "Corpus",
    "CountFunction",
    "Counts",
    "Decision",
    "EMRun",
    "Estimate",
    "ExpectedFit",
    "FibreCounts",
    "FisherInformation",
    "GeneralisedRun",
    "LimitCovariance",
    "MAPRun",
    "MergeReport",
    "Offer",
    "OriginalSkeletonCounts",
    "PlugIn",
    "Pooled",
    "PseudoShares",
    "RefinedShares",
    "ShareEstimator",
    "WithPrior",
    "complete_counts",
    "corner_operators",
    "count_system",
    "counts",
    "decide",
    "em",
    "em_round",
    "estimate",
    "expected_fit",
    "fibre_counts",
    "fisher_information",
    "generalised_em",
    "install",
    "limit_covariance",
    "local_round",
    "map_em",
    "map_round",
    "map_row_bound",
    "merge_back",
    "merge_back_from_data",
    "mixture_merge",
    "offer",
    "offer_mixture",
    "offer_partial",
    "prior_counts",
    "refined_shares",
    "share_enclosure",
    "share_map",
    "visit_box",
]
