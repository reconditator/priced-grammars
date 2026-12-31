"""SAFE MOVES: operations on shares, each followed by a re-solve.

Every move is a share or charge operation. A law named by a property (the escort, the geometric
mixture) is installed only as the share vector the chart reads off it; no
probability row is mixed, floored, smoothed or installed.

| module | moves |
|---|---|
| `mixing` | `mix` (with `charges=`: joint mixing), `assemble`, `shrink`, `shrink_margin`, `shrink_bound` (G44, G45, G53) |
| `ceiling` | `witness_share`, `selection_bound`, `ceiling_bound`, `charge_ceiling` (I.D15, I.19, III.D11, III.15; re-exported by `mixing`) |
| `softmax` | `to_logits`, `from_logits`, `softmax_shares`, `center_logits`, `temper` (G46, G52) |
| `laws` | `escort`, `escort_certificate`, `geometric_mix`, `size_tilt` (G83, G89; I.37) |
| `gradient` | `charge_gradient`, `charge_jacobian`, `statistic_gradient`, `statistic_jacobian`, `emphasis_gradient`, `null_emphasis`, `fisher_metric`, `moment_hessian`, `charge_hessian`, `jacobian_conditioning` (G47) |
| `tune` | `tune`: Levenberg–Marquardt, Gauss–Newton and Newton steps in share logits, every iterate a pricing (G47) |
| `likelihood` | `count_log_likelihood`, `loglik_gradient`, `fit_gradient`, `rows_jacobian`, `model_gradient`, `witness_pivots`, `jacobian_determinants` (VI.42, VI.D19, VI.44; G47) |
"""

from .ceiling import (
    CeilingBound,
    SelectionBound,
    ceiling_bound,
    selection_bound,
)
from .gradient import (
    BinaryFactors,
    FisherMetric,
    JacobianConditioning,
    charge_gradient,
    charge_hessian,
    charge_jacobian,
    emphasis_gradient,
    fisher_metric,
    jacobian_conditioning,
    moment_hessian,
    null_emphasis,
    statistic_gradient,
    statistic_jacobian,
)
from .laws import (
    EscortCertificate,
    escort,
    escort_certificate,
    geometric_mix,
    size_tilt,
)
from .likelihood import (
    JacobianDeterminants,
    count_log_likelihood,
    fit_gradient,
    jacobian_determinants,
    loglik_gradient,
    model_gradient,
    rows_jacobian,
    witness_pivots,
)
from .mixing import (
    ChargeCeiling,
    ComponentBound,
    ShrinkBound,
    ShrinkMargin,
    assemble,
    charge_ceiling,
    mix,
    shrink,
    shrink_bound,
    shrink_margin,
    witness_share,
)
from .softmax import (
    center_logits,
    from_logits,
    softmax_shares,
    temper,
    to_logits,
)
from .tune import (
    TuneRound,
    TuneRun,
    tune,
)

__all__ = [
    "BinaryFactors",
    "CeilingBound",
    "ChargeCeiling",
    "ComponentBound",
    "EscortCertificate",
    "FisherMetric",
    "JacobianConditioning",
    "JacobianDeterminants",
    "SelectionBound",
    "ShrinkBound",
    "ShrinkMargin",
    "TuneRound",
    "TuneRun",
    "assemble",
    "ceiling_bound",
    "center_logits",
    "charge_ceiling",
    "charge_gradient",
    "charge_hessian",
    "charge_jacobian",
    "count_log_likelihood",
    "emphasis_gradient",
    "escort",
    "escort_certificate",
    "fisher_metric",
    "fit_gradient",
    "from_logits",
    "geometric_mix",
    "jacobian_conditioning",
    "jacobian_determinants",
    "loglik_gradient",
    "mix",
    "model_gradient",
    "moment_hessian",
    "null_emphasis",
    "rows_jacobian",
    "selection_bound",
    "shrink",
    "shrink_bound",
    "shrink_margin",
    "size_tilt",
    "softmax_shares",
    "statistic_gradient",
    "statistic_jacobian",
    "temper",
    "to_logits",
    "tune",
    "witness_pivots",
    "witness_share",
]
