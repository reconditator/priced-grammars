/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral


/-!
# The coefficient form of Cauchy's power series

Mathlib's `cauchyPowerSeries f c R` is a `FormalMultilinearSeries`, and Mathlib's evaluation
lemma for it evaluates it at the constant tuple `fun _ => w`.  This file records
the value of `FormalMultilinearSeries.coeff`, i.e. the case `w = 1`, written as a single circle
integral of `f z / (z - c) ^ (n + 1)`: the form in which coefficient estimates start.

This file imports **only** `Mathlib`; it has no dependency on the rest of this library, the
contour-integral modules `PricedGrammars.Classical.ContourIntegral.Integral` and their
siblings included.

## Main results

* `coeff_cauchyPowerSeries` — `(cauchyPowerSeries f c R).coeff n = (2πi)⁻¹ ∮ f z / (z-c)^(n+1)`,
  for every `f : ℂ → E`, centre `c`, real radius `R` and `n`, with no hypothesis.

## Modeling decisions

* The coefficient is Mathlib's `FormalMultilinearSeries.coeff` of `cauchyPowerSeries f c R`, a
  vector in the complex normed space `E`; the integrand is written `((z - c) ^ (n + 1))⁻¹ • f z`.
* No hypothesis on `f` or `R` is needed: both sides unfold to the same Mathlib circle integral,
  so they agree also where that integral takes Mathlib's conventional value (for instance when
  `f` is not circle-integrable).

## Scope

* This is an identity between two expressions for the same coefficient. It does not state that
  `cauchyPowerSeries f c R` sums to `f` (that needs `f` complex-differentiable on the closed disc,
  Mathlib's power-series theory), and it gives no bound on the coefficient: bounds are in
  `PricedGrammars.Classical.SingularityAnalysis.CauchyBound`.

## References

Cauchy's coefficient formula is in Chapter IV of Flajolet and Sedgewick,
*Analytic Combinatorics*, Cambridge University Press, 2009.

## Tags

Cauchy integral, power series coefficient, circle integral
-/

@[expose] public section

open Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy's coefficient formula.**  The `n`-th coefficient of `cauchyPowerSeries f c R` is
`(2πi)⁻¹` times the circle integral of `f z / (z - c) ^ (n + 1)`. -/
theorem coeff_cauchyPowerSeries (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℕ) :
    (cauchyPowerSeries f c R).coeff n
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C(c, R), (((z - c) ^ (n + 1))⁻¹ • f z) := by
  have hint : ∀ z : ℂ, (z - c)⁻¹ ^ n • (z - c)⁻¹ • f z = ((z - c) ^ (n + 1))⁻¹ • f z := by
    intro z
    rw [smul_smul, ← inv_pow, ← pow_succ]
  simp only [cauchyPowerSeries, FormalMultilinearSeries.coeff,
    ContinuousMultilinearMap.mkPiRing_apply, hint]
  simp
