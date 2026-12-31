/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import PricedGrammars.Classical.ContourIntegral.DeltaDeform

/-!
# The Δ-domain transfer for every exponent `α ≥ 0`

`PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate` proves the Flajolet–Odlyzko
`O`-transfer on a Δ-domain for `0 ≤ α < 1`. The restriction is the incomplete Γ-integral `∫₀^T
t^(−α) e^(−k n t) dt ≤ Γ(1−α)/(k n)^(1−α)`, which needs `1 − α > 0`: at `α = 1` the integrand is not
integrable at `0`.

This file removes the restriction.  For `α ≥ 1` the ray integral is bounded **without**
integrating the singular factor at all: on the notch edge the parameter runs over `[1/n, T]`,
so `t^(−α) ≤ (1/n)^(−α) = n^α` throughout, and only the exponential is integrated:

```
∫_{1/n}^T t^(−α) e^(−k n t) dt  ≤  n^α · 1/(k n)  =  n^(α−1) / k.
```

That is the same order `n^(α−1)`, with the constant `1/k` in place of `Γ(1−α)/k^(1−α)`.

## Main definitions

* `Real.rayConst` — the ray constant, uniform in `α ≥ 0`.
* `Complex.deltaPiecesConst`, `Complex.deltaTransferConst` — the explicit constants.

## Main results

* `Complex.norm_contourIntegral_segment_ray_frozen_le` — the frozen-factor ray bound
  `C ε^(−α) / (k n)` on a ray piece starting at distance `ε > 0` from `1`.
* `Complex.norm_contourIntegral_segment_ray_le` — the ray-piece bound for every `α ≥ 0`, with the
  ray starting at distance `1/n`.
* `Complex.norm_pieces_deltaHankelPath_le` — the four pieces, for every `α ≥ 0`, `n ≥ 2`,
  `0 < φ < φ' < π/2` and `1 + 1/n < R < R₂`, under `‖f z‖ ≤ C ‖1 - z‖^(-α)` on `deltaDomain R₂ φ`.
* `Complex.norm_seriesCoeff_le_of_deltaDomain` — **the transfer, for every `α ≥ 0`**: `f`
  holomorphic on `deltaDomain R₂ φ` with `‖f z‖ ≤ C ‖1 - z‖^(-α)` there,
  `0 < φ < φ' < π/2`, `1 + 1/n < R < R₂`, `n ≥ 3`, a complete target space; then
  `‖[z^n] f‖ ≤ deltaTransferConst C α φ' R · n^(α-1)`.
* `Complex.exists_norm_seriesCoeff_le_of_deltaDomain` — its `∃ K` form at every `n ≥ 1`, under
  `1 + 1/3 < R`.

## Modeling decisions

* The domain, the growth hypothesis `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)`, the coefficient `seriesCoeff f 0 n`
  and the contour `Complex.deltaHankelPath R (1/n) φ'` are those of
  `PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate`; only the bound on the two
  notch edges changes.
* **One constant for every exponent.** `Real.rayConst α c T` is the maximum of the incomplete-Γ
  term and the frozen term `1/k`, so the transfer constant `Complex.deltaTransferConst` is a single
  formula with no case split on `α < 1`; for `C ≥ 0` it is at least
  `Complex.deltaTransferConstGamma C α φ' R`, the two differing only in the ray term.
* `Real.Gamma (1 − α)` is a real number for every `α` (negative for some `α > 1`); the maximum
  makes its sign irrelevant to the validity of the bound.

## Scope

* **Only an `O`-bound.** The conclusion is a one-sided upper bound `K n^(α-1)` with an explicit,
  non-optimal constant; no asymptotic equivalence, lower bound or `o`-transfer is stated.
* **`α ≥ 0` is required**; negative exponents (functions vanishing at the
  singularity) are not covered.
* **Index range.** The explicit-constant transfer holds for `n ≥ 3` with `1 + 1/n < R`; the
  `∃ K` form covers `n ≥ 1`.
* **One singularity** on the circle of convergence, normalised to `1`.

## Implementation notes

### How the two branches are combined

`Complex.norm_contourIntegral_segment_ray_frozen_le` does **not** repeat the ray argument: it
instantiates `Complex.norm_contourIntegral_segment_ray_le_of_lt_one` at exponent `0` — where the
incomplete Γ-estimate reads `Γ(1)/(k n)^1 = 1/(k n)`, i.e. exactly the elementary bound — with
the enlarged constant `C ε^(−α)`, on the set which is the ray itself.  The two branches are
then merged by `Real.rayConst α c T = max (Γ(1−α)/k^(1−α)) (1/k)`.

**Why a maximum and not a sum.**  `Real.Gamma (1 − α)` is *negative* for some `α > 1`
(`Γ(−1/2) = −2√π`), so adding the two terms could produce a constant smaller than either
branch needs.  A maximum is uniformly valid, and it is `if`-free, so the statement of
`Complex.deltaTransferConst` has no case split in it.

## References

* P. Flajolet and A. Odlyzko, *Singularity analysis of generating functions*, SIAM J. Discrete
  Math. 3 (1990), Theorem 1.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Chapter VI.3.

## Tags

singularity analysis, Delta-domain, transfer theorem, asymptotics
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory

noncomputable section

namespace Real

/-- **The ray constant, uniform in `α ≥ 0`.** For `α < 1` the ray integral is bounded by the
incomplete Γ-integral `Γ(1−α)/k^(1−α)`, `k = Real.dampRate c T` being the damping rate; for `α ≥ 1`
the singular factor is frozen at its worst value and only the exponential is integrated, giving
`1/k`. Taking the maximum is what makes one statement cover both, and it is cheaper than a
case-split constant: `Real.Gamma (1 − α)` is *negative* for some `α > 1` (e.g. `Γ(−1/2) < 0`), so
the two terms may not be added. At `c = 0` the rate is `0` and, division by zero being `0`, so is
the value. -/
def rayConst (α c T : ℝ) : ℝ :=
  max (Real.Gamma (1 - α) / dampRate c T ^ (1 - α)) (1 / dampRate c T)

/-- The ray constant is positive for `c > 0` and `T ≥ 0`. -/
theorem rayConst_pos {α c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) : 0 < rayConst α c T := by
  have hk : 0 < dampRate c T := dampRate_pos hc hT
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- The ray constant dominates the `α < 1` term. -/
theorem Gamma_div_le_rayConst (α c T : ℝ) :
    Real.Gamma (1 - α) / dampRate c T ^ (1 - α) ≤ rayConst α c T := le_max_left _ _

/-- The ray constant dominates the frozen term. -/
theorem one_div_le_rayConst (α c T : ℝ) : 1 / dampRate c T ≤ rayConst α c T :=
  le_max_right _ _

end Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## The ray piece for a large exponent -/

/-- **The frozen-factor ray bound.**  For any `α ≥ 0`, freezing `t ^ (−α)` at its worst value
`ε ^ (−α)` on `[ε, T]` and integrating only the exponential gives
`‖∫_ray‖ ≤ C ε^(−α) / (k n)`.

It is `Complex.norm_contourIntegral_segment_ray_le_of_lt_one` read at exponent `0` with the enlarged
constant `C ε^(−α)`: at exponent `0` the incomplete Γ-estimate is `Γ(1)/(kn)^1 = 1/(kn)`, which is
exactly the elementary bound. Here `k = Real.dampRate c T` with `c = cos θ > 0`, `C ≥ 0`,
`0 < ε ≤ T`, `n ≥ 1`, and `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` on a set `S` that contains the ray piece. -/
theorem norm_contourIntegral_segment_ray_frozen_le {f : ℂ → E} {S : Set ℂ} {C α c T ε θ : ℝ}
    {n : ℕ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hc : 0 < c) (hcθ : Real.cos θ = c)
    (hε : 0 < ε) (hεT : ε ≤ T) (hn : 0 < n)
    (hmem : ∀ t ∈ Icc ε T, circleMap 1 t θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.segment (circleMap 1 ε θ) (circleMap 1 T θ)) (coeffIntegrand f n)‖
      ≤ C * ε ^ (-α) * (1 / (Real.dampRate c T * (n : ℝ))) := by
  have hmem' : ∀ t ∈ Icc ε T,
      circleMap 1 t θ ∈ (fun t : ℝ => circleMap 1 t θ) '' Icc ε T := fun t ht => ⟨t, ht, rfl⟩
  have hbd' : ∀ z ∈ (fun t : ℝ => circleMap 1 t θ) '' Icc ε T,
      ‖f z‖ ≤ (C * ε ^ (-α)) * ‖1 - z‖ ^ (-(0 : ℝ)) := by
    rintro z ⟨t, ht, rfl⟩
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hε ht.1
    have hdist : ‖1 - circleMap 1 t θ‖ = t := by
      rw [norm_sub_rev, norm_circleMap_one_sub, abs_of_pos ht0]
    have h1 := hbd _ (hmem t ht)
    rw [hdist] at h1
    have h2 : t ^ (-α) ≤ ε ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hε ht.1 (by linarith)
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  have h := norm_contourIntegral_segment_ray_le_of_lt_one (α := 0) (C := C * ε ^ (-α))
    (S := (fun t : ℝ => circleMap 1 t θ) '' Icc ε T) (n := n)
    (by norm_num) (by positivity) hc hcθ hε hεT hn hmem' hbd'
  simpa [Real.Gamma_one] using h

/-! ## The ray piece for every exponent -/

/-- **The ray-piece bound for every `α ≥ 0`.** With the small circle's radius `1/n`, each of the two
notch edges contributes at most `C · rayConst α (cos θ) T · n^(α−1)`, whichever side of `1` the
exponent lies on. Here `cos θ > 0`, `C ≥ 0`, `n ≥ 1`, `1/n ≤ T`, and `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` on a
set that contains the edge. -/
theorem norm_contourIntegral_segment_ray_le {f : ℂ → E} {S : Set ℂ} {C α c T θ : ℝ} {n : ℕ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hc : 0 < c) (hcθ : Real.cos θ = c)
    (hn : 0 < n) (hεT : 1 / (n : ℝ) ≤ T)
    (hmem : ∀ t ∈ Icc (1 / (n : ℝ)) T, circleMap 1 t θ ∈ S)
    (hbd : ∀ z ∈ S, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) θ) (circleMap 1 T θ))
        (coeffIntegrand f n)‖
      ≤ C * Real.rayConst α c T * (n : ℝ) ^ (α - 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := hn
  have hεpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hT : (0 : ℝ) ≤ T := le_trans hεpos.le hεT
  have hk : 0 < Real.dampRate c T := Real.dampRate_pos hc hT
  have hmα : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg hnR.le _
  rcases lt_or_ge α 1 with hlt | hge
  · refine le_trans (le_trans (norm_contourIntegral_segment_ray_le_of_lt_one hlt hC hc hcθ
      hεpos hεT hn hmem hbd) (Real.ray_bound_le hk hn1)) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.Gamma_div_le_rayConst α c T) hC) hmα
  · refine le_trans (norm_contourIntegral_segment_ray_frozen_le hα hC hc hcθ hεpos hεT hn
      hmem hbd) ?_
    have hrw : C * (1 / (n : ℝ)) ^ (-α) * (1 / (Real.dampRate c T * (n : ℝ)))
        = C * (1 / Real.dampRate c T) * ((n : ℝ) ^ α / (n : ℝ)) := by
      rw [Real.one_div_rpow_neg_eq_rpow hnR]
      field_simp
    rw [hrw, Real.rpow_div_self_eq_rpow_sub_one hnR]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.one_div_le_rayConst α c T) hC) hmα

/-! ## The four pieces, for every exponent -/

/-- The four-piece constant, uniform in `α ≥ 0`. -/
def deltaPiecesConst (C α φ' R : ℝ) : ℝ :=
  C * (2 * Real.pi * (R - 1) ^ (-α - 1)
    + 2 * Real.rayConst α (Real.cos φ') (deltaRadius R φ') + 32 * Real.pi)

/-- The transfer constant, uniform in `α ≥ 0`: `deltaPiecesConst` divided by `2π`, rounded
up.  For `α < 1` it differs from `Complex.deltaTransferConstGamma` only by replacing the
incomplete-Γ term with the maximum of that term and the frozen one. -/
def deltaTransferConst (C α φ' R : ℝ) : ℝ :=
  C * ((R - 1) ^ (-α - 1) + Real.rayConst α (Real.cos φ') (deltaRadius R φ') + 16)

/-- Dividing the four-piece constant by `2π` lands inside the transfer constant, for `C ≥ 0` and a
positive damping rate `Real.dampRate (Real.cos φ') (deltaRadius R φ')`. -/
theorem deltaPiecesConst_le {C α φ' R : ℝ} (hC : 0 ≤ C)
    (hk : 0 < Real.dampRate (Real.cos φ') (deltaRadius R φ')) :
    deltaPiecesConst C α φ' R ≤ 2 * Real.pi * deltaTransferConst C α φ' R := by
  have hπ := Real.pi_gt_three
  have hG : (0 : ℝ) ≤ Real.rayConst α (Real.cos φ') (deltaRadius R φ') :=
    le_trans (by positivity) (Real.one_div_le_rayConst α (Real.cos φ') (deltaRadius R φ'))
  rw [deltaPiecesConst, deltaTransferConst]
  nlinarith [hC, hG, hπ, mul_nonneg hC hG]

/-- **The four pieces of the Δ-contour, for every `α ≥ 0`.** Identical to
`Complex.norm_pieces_deltaHankelPath_le_of_lt_one` except that the two notch edges are bounded by
`Complex.norm_contourIntegral_segment_ray_le`, which covers `α ≥ 1` as well. Here `1 < R < R₂`,
`α ≥ 0`, `n ≥ 2`, `0 < φ < φ' < π/2`, `1 + 1/n < R`, and `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` on
`deltaDomain R₂ φ`. -/
theorem norm_pieces_deltaHankelPath_le {f : ℂ → E} {R₂ R C α φ φ' : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα0 : 0 ≤ α) (hn : 2 ≤ n)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hεR : 1 + 1 / (n : ℝ) < R)
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
        (coeffIntegrand f n)‖
      + ‖contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
          (circleMap 1 (1 / (n : ℝ)) (2 * Real.pi - φ'))) (coeffIntegrand f n)‖
      + ‖contourIntegral (Path.arc 1 (1 / (n : ℝ)) φ' (2 * Real.pi - φ'))
          (coeffIntegrand f n)‖
      + ‖contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) φ')
          (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n)‖
      ≤ deltaPiecesConst C α φ' R * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (zero_mem_deltaDomain (by linarith) (by linarith [Real.pi_pos])))
  have hπ := Real.pi_pos
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hm : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hε : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hε1 : (1 : ℝ) / (n : ℝ) < 1 := by rw [div_lt_one hm0]; linarith
  have hT : 0 < deltaRadius R φ' := deltaRadius_pos hR hφ'0 hφ'2
  have hεT : (1 : ℝ) / (n : ℝ) ≤ deltaRadius R φ' := le_deltaRadius hR hε hεR hφ'0 hφ'2
  have hc : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'2⟩
  have hconj : Real.cos (2 * Real.pi - φ') = Real.cos φ' := by
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
  obtain ⟨hδA0, hδAπ⟩ := deltaAngle_mem hR hφ'0 hφ'2
  have hA : ‖contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
      (coeffIntegrand f n)‖
      ≤ 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (n : ℝ) ^ (α - 1) :=
    le_trans (norm_contourIntegral_arc_outer_le hR hC hα0 hδA0 hδAπ.le
      (fun θ hθ => circleMap_outer_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 hθ.1 hθ.2) hbd)
      (Real.outerArc_bound_le hR hC hα0 hn1)
  have hDrw : circleMap 0 R (deltaAngle R φ') = circleMap 1 (deltaRadius R φ') φ' :=
    circleMap_deltaAngle hR
  have hD : ‖contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) φ')
      (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n)‖
      ≤ C * Real.rayConst α (Real.cos φ') (deltaRadius R φ') * (n : ℝ) ^ (α - 1) := by
    rw [hDrw]
    exact norm_contourIntegral_segment_ray_le hα0 hC hc rfl hn0 hεT
      (fun t ht => circleMap_one_ray_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 rfl
        (lt_of_lt_of_le hε ht.1) ht.2) hbd
  have hBrw : circleMap 0 R (2 * Real.pi - deltaAngle R φ')
      = circleMap 1 (deltaRadius R φ') (2 * Real.pi - φ') :=
    circleMap_deltaAngle_conj hR
  have hB : ‖contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
      (circleMap 1 (1 / (n : ℝ)) (2 * Real.pi - φ'))) (coeffIntegrand f n)‖
      ≤ C * Real.rayConst α (Real.cos φ') (deltaRadius R φ') * (n : ℝ) ^ (α - 1) := by
    rw [hBrw, ← Path.segment_symm, contourIntegral_symm, norm_neg]
    exact norm_contourIntegral_segment_ray_le (c := Real.cos φ') hα0 hC hc hconj hn0 hεT
      (fun t ht => circleMap_one_ray_mem_deltaDomain hR hRR₂ hφ0 hφφ' hφ'2 hconj
        (lt_of_lt_of_le hε ht.1) ht.2) hbd
  have hCc : ‖contourIntegral (Path.arc 1 (1 / (n : ℝ)) φ' (2 * Real.pi - φ'))
      (coeffIntegrand f n)‖ ≤ 32 * Real.pi * C * (n : ℝ) ^ (α - 1) :=
    le_trans (norm_contourIntegral_smallCircle_coeff_le hC hε hε1 hφ'0 hφ'2
      (fun θ hθ => circleMap_one_small_mem_deltaDomain hRR₂ hφ0 hφφ' hφ'2 hε hεR
        hθ.1 hθ.2) hbd) (Real.smallCircle_bound_le hC hn)
  have hexp : deltaPiecesConst C α φ' R * (n : ℝ) ^ (α - 1)
      = 2 * Real.pi * (C * (R - 1) ^ (-α - 1)) * (n : ℝ) ^ (α - 1)
        + C * Real.rayConst α (Real.cos φ') (deltaRadius R φ') * (n : ℝ) ^ (α - 1)
        + 32 * Real.pi * C * (n : ℝ) ^ (α - 1)
        + C * Real.rayConst α (Real.cos φ') (deltaRadius R φ') * (n : ℝ) ^ (α - 1) := by
    rw [deltaPiecesConst]; ring
  rw [hexp]
  linarith [hA, hB, hCc, hD]

/-! ## The Δ-domain transfer for every exponent -/

variable [CompleteSpace E]

/-- **The Flajolet–Odlyzko `O`-transfer on a Δ-domain, for every exponent `α ≥ 0`**: for `f`
holomorphic on the Δ-domain with radius `R₂` and angle `φ`, `‖f z‖ ≤ C·‖1 − z‖^(−α)` there, `n ≥ 3`,
`1 + 1/n < R < R₂` and `0 < φ < φ' < π/2`, `‖[z^n] f‖ ≤ deltaTransferConst C α φ' R · n^(α − 1)`.
This is `Complex.norm_seriesCoeff_le_of_deltaDomain_of_lt_one` with the restriction `α < 1` removed:
the notch edges are bounded by `Complex.norm_contourIntegral_segment_ray_le`, which freezes the
singular factor when the incomplete Γ-integral diverges. -/
theorem norm_seriesCoeff_le_of_deltaDomain {f : ℂ → E} {R₂ R C α φ φ' : ℝ} {n : ℕ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα0 : 0 ≤ α) (hn : 3 ≤ n)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hεR : 1 + 1 / (n : ℝ) < R)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ))
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖seriesCoeff f 0 n‖ ≤ deltaTransferConst C α φ' R * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (zero_mem_deltaDomain (by linarith) (by linarith [Real.pi_pos])))
  have hπ := Real.pi_pos
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hm : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2 : 2 ≤ n := by omega
  have hε : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hε1 : (1 : ℝ) / (n : ℝ) < 1 := by rw [div_lt_one hm0]; linarith
  have hR₂1 : (1 : ℝ) ≤ R₂ := by linarith
  have hφπ2 : φ < Real.pi / 2 := by linarith
  have hc : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'2⟩
  have hT : 0 < deltaRadius R φ' := deltaRadius_pos hR hφ'0 hφ'2
  have hk : 0 < Real.dampRate (Real.cos φ') (deltaRadius R φ') := Real.dampRate_pos hc hT.le
  have hεhalf : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hball : closedBall (0 : ℂ) (1 / 2) ⊆ deltaDomain R₂ φ := by
    intro z hz
    refine ball_subset_deltaDomain hR₂1 hφπ2 ?_
    have : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    simp only [mem_ball, dist_eq_norm, sub_zero]
    linarith
  have hdcc : DiffContOnCl ℂ f (ball 0 (1 / 2 : ℝ)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact hf.mono hball
  have hdeform := contourIntegral_circle_eq_deltaHankel (f := coeffIntegrand f n)
    (R₂ := R₂) (R := R) (r := 1 / 2) (ε := 1 / (n : ℝ)) (φ := φ) (φ' := φ')
    (by norm_num) (by norm_num) hε hεR hRR₂ (by linarith) hφ0 hφφ' hφ'2
    (differentiableOn_coeffIntegrand_punctured_deltaDomain hf)
  rw [norm_seriesCoeff_eq_norm_contourIntegral (by norm_num) hdcc n, hdeform,
    contourIntegral_deltaHankelPath_coeffIntegrand hR hRR₂ hε hεR hε1 hφ0 hφφ' hφ'2 hf,
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hpieces := norm_pieces_deltaHankelPath_le (f := f) (R₂ := R₂) hR hRR₂ hα0 hn2
    hφ0 hφφ' hφ'2 hεR hbd
  set A := contourIntegral (Path.arc 0 R (deltaAngle R φ') (2 * Real.pi - deltaAngle R φ'))
    (coeffIntegrand f n)
  set B := contourIntegral (Path.segment (circleMap 0 R (2 * Real.pi - deltaAngle R φ'))
    (circleMap 1 (1 / (n : ℝ)) (2 * Real.pi - φ'))) (coeffIntegrand f n)
  set Cs := contourIntegral (Path.arc 1 (1 / (n : ℝ)) φ' (2 * Real.pi - φ'))
    (coeffIntegrand f n)
  set D := contourIntegral (Path.segment (circleMap 1 (1 / (n : ℝ)) φ')
    (circleMap 0 R (deltaAngle R φ'))) (coeffIntegrand f n)
  have t1 := norm_add_le (A + B - Cs) D
  have t2 := norm_sub_le (A + B) Cs
  have t3 := norm_add_le A B
  have hmα : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg hm0.le _
  have hconst := deltaPiecesConst_le (C := C) (α := α) (φ' := φ') (R := R) hC hk
  nlinarith [hpieces, t1, t2, t3, hmα, hconst]

/-- The Δ-domain transfer for every `α ≥ 0`, with the constant existentially quantified and the
index range `n ≥ 1`. Here `f` is holomorphic on `deltaDomain R₂ φ` and `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)`
there, with `0 < φ < φ' < π/2` and `4/3 < R < R₂`. -/
theorem exists_norm_seriesCoeff_le_of_deltaDomain {f : ℂ → E} {R₂ R C α φ φ' : ℝ}
    (hR : 1 < R) (hRR₂ : R < R₂) (hα0 : 0 ≤ α)
    (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2) (hεR : 1 + 1 / (3 : ℝ) < R)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ φ))
    (hbd : ∀ z ∈ deltaDomain R₂ φ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ‖seriesCoeff f 0 n‖ ≤ K * (n : ℝ) ^ (α - 1) := by
  have hC : 0 ≤ C := nonneg_of_norm_zero_le (f := f) (α := α)
    (hbd 0 (zero_mem_deltaDomain (by linarith) (by linarith [Real.pi_pos])))
  have hπ := Real.pi_pos
  have hφ'0 : 0 < φ' := lt_trans hφ0 hφφ'
  have hc : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'2⟩
  have hT : 0 < deltaRadius R φ' := deltaRadius_pos hR hφ'0 hφ'2
  have hG : (0 : ℝ) ≤ Real.rayConst α (Real.cos φ') (deltaRadius R φ') :=
    (Real.rayConst_pos hc hT.le).le
  have hK0 : 0 ≤ deltaTransferConst C α φ' R := by
    have h1 : (0 : ℝ) ≤ (R - 1) ^ (-α - 1) := Real.rpow_nonneg (by linarith) _
    rw [deltaTransferConst]
    nlinarith
  have h2α : (0 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max (deltaTransferConst C α φ' R)
    (max ‖seriesCoeff f 0 1‖ (‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α))),
    le_max_of_le_left hK0, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · interval_cases n
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]
      exact le_max_of_le_right (le_max_left ‖seriesCoeff f 0 1‖
        (‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α)))
    · have hb : ‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α)
          ≤ max (deltaTransferConst C α φ' R)
            (max ‖seriesCoeff f 0 1‖ (‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α))) :=
        le_max_of_le_right (le_max_right _ _)
      have hid : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have hstep := mul_le_mul_of_nonneg_right hb (le_of_lt
        (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (α - 1)))
      calc ‖seriesCoeff f 0 2‖
          = ‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) := by
            rw [mul_assoc, hid, mul_one]
        _ ≤ max (deltaTransferConst C α φ' R)
            (max ‖seriesCoeff f 0 1‖ (‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α)))
              * (2 : ℝ) ^ (α - 1) := hstep
        _ = max (deltaTransferConst C α φ' R)
            (max ‖seriesCoeff f 0 1‖ (‖seriesCoeff f 0 2‖ * (2 : ℝ) ^ (1 - α)))
              * ((2 : ℕ) : ℝ) ^ (α - 1) := by norm_num
  · have hm : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hεn : 1 + 1 / (n : ℝ) < R := by
      have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
      linarith
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg hm0.le _
    exact (norm_seriesCoeff_le_of_deltaDomain hR hRR₂ hα0 hge hφ0 hφφ' hφ'2
      hεn hf hbd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)

end Complex
