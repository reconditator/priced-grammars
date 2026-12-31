/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelian
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRate

/-!
# A first-return series that converges beyond the inverse convergence norm

Let `K` be a nonnegative kernel, `o` a state, `ρ` the convergence norm at `o` and `F_o` the
first-return series at `o`. When `F_o` is finite at some point `w > 1/ρ` (it converges beyond
`1/ρ`, the strong form of R-positivity), the first-return mass at `1/ρ` is exactly `1`, the
derivative of `F_o` at `1/ρ` is finite, and `o` is R-positive.

## Main results

* `NonnegKernel.evalENNReal_firstReturnSeries_inv_convergenceNorm_eq_one` — `F_o(1/ρ) = 1` when
  `F_o(w) < ∞` for some `w > 1/ρ`.
* `NonnegKernel.evalENNReal_derivative_firstReturnSeries_ne_top` — `F_o′(1/ρ) < ∞` under the same
  hypothesis.
* `NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_ne_top` — `o` is R-positive under the
  same hypothesis.

## Modeling decisions

* `1/ρ` is `(NonnegKernel.convergenceNorm K o)⁻¹` in `[0, ∞]`; the derivative is Mathlib's formal
  derivative `PowerSeries.derivative`, evaluated by `PowerSeries.evalENNReal`.
* No irreducibility is assumed: every statement is at the one state `o`.

## Scope

* The converse (from `F_o(1/ρ) = 1` and `F_o′(1/ρ) < ∞` to convergence beyond `1/ρ`) is not claimed.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6.

## Tags

nonnegative kernel, first-return series, convergence norm, R-positive, strong R-positivity
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **A first-return series converging beyond `1/ρ` equals `1` at `1/ρ`**: if `F_o(w) < ∞` for
some `w > (convergenceNorm K o)⁻¹`, then `F_o((convergenceNorm K o)⁻¹) = 1`. -/
theorem evalENNReal_firstReturnSeries_inv_convergenceNorm_eq_one {K : NonnegKernel ι} {o : ι}
    {w : ℝ≥0∞} (hw : (convergenceNorm K o)⁻¹ < w)
    (hfw : evalENNReal (firstReturnSeries K o) w ≠ ⊤) :
    evalENNReal (firstReturnSeries K o) (convergenceNorm K o)⁻¹ = 1 := by
  set z₀ := (convergenceNorm K o)⁻¹
  refine le_antisymm (evalENNReal_firstReturnSeries_le_one K o) (not_lt.1 fun hlt => ?_)
  have hcont := tendsto_evalENNReal_nhdsGT (firstReturnSeries K o) hw hfw
  have hev : ∀ᶠ z in 𝓝[>] z₀, evalENNReal (firstReturnSeries K o) z < 1 :=
    hcont.eventually (eventually_lt_nhds hlt)
  have : (𝓝[>] z₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨w, hw⟩
  obtain ⟨z, hz1, hz⟩ := (hev.and self_mem_nhdsWithin).exists
  have hP : evalENNReal (transitionSeries K o o) z ≠ ⊤ := by
    rw [evalENNReal_transitionSeries_self, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hz1).ne'
  have hle := le_radiusENNReal_of_evalENNReal_ne_top hP
  rw [radiusENNReal, ← convergenceNorm_eq_coeffGrowthRate] at hle
  exact absurd hz (not_lt.2 hle)

/-- **The derivative of the first-return series at `1/ρ` is finite** when the series converges
beyond `1/ρ`: `F_o′((convergenceNorm K o)⁻¹) < ∞`. -/
theorem evalENNReal_derivative_firstReturnSeries_ne_top {K : NonnegKernel ι} {o : ι}
    {w : ℝ≥0∞} (hw : (convergenceNorm K o)⁻¹ < w)
    (hfw : evalENNReal (firstReturnSeries K o) w ≠ ⊤) :
    evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) (convergenceNorm K o)⁻¹ ≠ ⊤ :=
  evalENNReal_derivative_ne_top_of_lt_radiusENNReal
    (coeff_ne_top_of_evalENNReal_ne_top (ne_bot_of_gt hw) hfw)
    (hw.trans_le (le_radiusENNReal_of_evalENNReal_ne_top hfw))

/-- A first-return series converging beyond `1/ρ` makes `o` R-positive. -/
theorem isRPositive_of_evalENNReal_firstReturnSeries_ne_top {K : NonnegKernel ι} {o : ι}
    {w : ℝ≥0∞} (hw : (convergenceNorm K o)⁻¹ < w)
    (hfw : evalENNReal (firstReturnSeries K o) w ≠ ⊤) : K.IsRPositive o :=
  isRPositive_of_evalENNReal_firstReturnSeries_eq_one
    (evalENNReal_firstReturnSeries_inv_convergenceNorm_eq_one hw hfw) hw hfw

end NonnegKernel
