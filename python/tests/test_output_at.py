"""`solve.output_at`, the pricing output at unnormalised shares read off a hand-built system (I.12(a), (b),
(c); Lean PricedGrammars.Book.ChapterI.isNonnegFixedPoint_theory_of_isUnnormalizedShares, PricedGrammars.Book.ChapterI.pricingOutput_theory_of_sum_le, PricedGrammars.Book.ChapterI.witness_overweight_not_isSubcriticalLaw, PricedGrammars.Book.ChapterI.witness_selfLoop_tendsto_chargedIter_not_productive).

Unnormalised shares are no share vector: they reach only a `solve.System` built by hand. `output_at` reads the rows,
the mean matrix and the expected charge `(I − M)⁻¹d` at the system's fixed point; nothing is installed.
"""

import math

import numpy as np
import pytest
from witnesses import W_I_12_c_overweight, W_I_12_c_self_loop

from scfg import solve
from scfg.errors import InvalidArgument


def test_overweight_witness_is_supercritical():
    """I.12(c), second witness: `m = (1, 4)`, `γ ≡ 1`: `Γ̄ = (√17 − 1)/4`, mean offspring `4Γ̄/(1 + 2Γ̄) ≈ 1.219`,
    no finite accumulated charge; the rows still sum to one at the fixed point but the shares sum to `5 > 2`."""
    out = solve.output_at(W_I_12_c_overweight.system())
    root = (math.sqrt(17) - 1) / 4
    assert out.fixed_point[0] == pytest.approx(root, rel=1e-12)
    assert out.mean_matrix[0, 0] == pytest.approx(4 * root / (1 + 2 * root), rel=1e-12)
    assert round(out.spectral_radius, 3) == 1.219 and not out.subcritical
    assert out.accumulated is None
    assert out.share_sums[0] == 5 and not out.normalised
    assert out.rows == pytest.approx([1 * root / (2 * 1.0), 4 * root / (2 * (1 + 2 * root))], rel=1e-12)
    assert out.residual <= 1e-12


def test_overweight_witness_floor_and_bound():
    """I.12(a) at the overweight witness: `n_R γ_min/Σ m = 2/5 ≤ Γ̄ ≤ bnd_{γ,m}`."""
    sys = W_I_12_c_overweight.system()
    out = solve.output_at(sys)
    bound = solve.structural_bound(W_I_12_c_overweight.grammar(), sys.gamma, sys.m)
    assert 2 / 5 <= out.fixed_point[0] <= bound[0]


@pytest.mark.parametrize("shares", [(0.5, 1.0), (1.5, 0.25), (0.2, 0.2), (1.0, 1.0), (0.6, 1.4), (1.9, 0.1)])
def test_subnormal_shares_price_subcritically_below_the_expected_charge(shares):
    """I.12(b): `Σ m ≤ n_R` gives subcritical rows whose accumulated charge is `≤ Γ̄`, equal iff `Σ m = n_R`;
    the rows are a proper law at every fixed point."""
    out = solve.output_at(W_I_12_c_overweight.system(shares))
    assert out.subcritical
    if math.isclose(sum(shares), 2.0):
        assert out.normalised
        assert out.accumulated[0] == pytest.approx(out.fixed_point[0], rel=1e-12)
    else:
        assert out.accumulated[0] < out.fixed_point[0] * (1 - 1e-9)
    assert out.row_sums[0] == pytest.approx(1.0, rel=1e-14)


def test_two_rule_system_at_mixed_share_sums():
    """I.12(b) on two rules: equality of the accumulated charge holds at no rule unless every rule is normalised."""
    C = np.array([[0, 0], [1, 1], [0, 0], [1, 0]], dtype=float)  # A → ε | A B,  B → ε | A
    rule_of = np.array([0, 0, 1, 1])
    n = np.array([2.0, 2.0])
    full = solve.output_at(solve.System(np.array([1.0, 2.0, 1.5, 0.5]), C, np.array([0.7, 1.3, 1.1, 0.9]), n, rule_of))
    assert full.normalised and np.allclose(full.accumulated, full.fixed_point, rtol=1e-11)
    part = solve.output_at(solve.System(np.array([1.0, 2.0, 1.5, 0.5]), C, np.array([0.7, 1.3, 0.8, 0.9]), n, rule_of))
    assert not part.normalised
    assert np.all(part.accumulated <= part.fixed_point * (1 + 1e-12))
    assert np.any(part.accumulated < part.fixed_point * (1 - 1e-9))


@pytest.mark.parametrize("gamma", [0.3, 1.0, 7.5])
def test_self_loop_reads_a_critical_output_at_the_given_fixed_point(gamma):
    """I.12(c), first witness: `R → ⟨R⟩` at `m = 2`: the fixed point `γ` read as given gives the row one and
    `ρ(M) = 1` (no accumulated charge)."""
    sys = W_I_12_c_self_loop.system(gamma)
    out = solve.output_at(sys, np.array([gamma]))
    assert out.rows[0] == pytest.approx(1.0, rel=1e-15)
    assert out.spectral_radius == pytest.approx(1.0, rel=1e-15)
    assert out.accumulated is None


def test_refusals():
    sys = W_I_12_c_overweight.system()
    with pytest.raises(InvalidArgument):
        solve.output_at(sys, np.array([-1.0]))
    with pytest.raises(InvalidArgument):
        solve.output_at(sys, np.array([1.0, 2.0]))
