/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.BoltzmannMean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.RCLike.Basic

/-!
# Series indexed by sizes: moments, derivatives and the mean size

Let every element `i` of a type carry a size `a i ∈ ℕ`, and read the generating series
`M₀(y) = Σ_i y^{a i}` over the positive reals where it converges. Its *moments*
`M_k(y) = Σ_i (a i)^k·y^{a i}` converge wherever `M₀` converges at a larger point, and inside
the domain of convergence the series may be differentiated term by term:
`M_k' = M_{k+1}/y`. The *mean size* `M₁/M₀` (the mean of the size under the masses
`y^{a i}/M₀(y)`) therefore has derivative `(M₂·M₀ − M₁²)/(y·M₀²)`, the variance of the size
divided by `y`, and it is strictly increasing as soon as two elements have different sizes.

These are the unit-weight case `w ≡ 1` of the weighted Boltzmann model of
`PricedGrammars.Classical.Combinatorics.BoltzmannMean`; the series and the mean here are those of
that module, by `moment_eq_boltzmannMoment` and `mean_eq_boltzmannMeanSize`.

## Main definitions

* `Boltzmann.SizeSeries.moment` — the moment series `Σ_i (a i)^k·y^{a i}`.
* `Boltzmann.SizeSeries.mean` — the mean size `M₁/M₀`.

## Main results

* `Boltzmann.SizeSeries.summable_moment_of_lt` — below a point of convergence every moment
  converges.
* `Boltzmann.SizeSeries.hasDerivAt_moment` — term-by-term differentiation, `M_k' = M_{k+1}/y`.
* `Boltzmann.SizeSeries.hasDerivAt_mean` — the derivative of the mean size (a nonempty family).
* `Boltzmann.SizeSeries.strictMonoOn_mean`, `Boltzmann.SizeSeries.continuousOn_mean` — the mean size
  is continuous
  (a nonempty family) and, when two sizes differ, strictly increasing on the domain of
  convergence.

## Modeling decisions

* **The domain of convergence is an interval `(0, r)`** with `r ∈ [0, ∞]`, read as the set of
  positive reals `y` with `ENNReal.ofReal y < r`; the hypothesis is that `M₀` converges at every
  point of it. Outside the domain the series are Mathlib's junk `tsum`. The facts about this set
  alone are `Boltzmann.isOpen_domain`, `Boltzmann.ordConnected_domain` and
  `ENNReal.exists_gt_of_ofReal_lt`.
* `SizeSeries.moment a k` is `Boltzmann.moment (fun _ => 1) a k` (`moment_eq_boltzmannMoment`);
  the unit-weight form is kept because its series carry no weight factor.

## Scope

Only positive arguments are treated; nothing is said at the endpoint `r` or at `0`. Weighted
sizes, Noack's variance form of the derivative and the constant case are stated only in the
weighted module `PricedGrammars.Classical.Combinatorics.BoltzmannMean`.

## References

* P. Duchon, P. Flajolet, G. Louchard and G. Schaeffer, *Boltzmann samplers for the random
  generation of combinatorial structures*, Combin. Probab. Comput. 13 (2004), 577–625.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009.

## Tags

generating series, power series, term-by-term differentiation, mean size, variance
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace Boltzmann.SizeSeries

variable {ι : Type*} (a : ι → ℕ)

/-- **The `k`-th moment series** of a sized family: `M_k(y) = Σ_i (a i)^k·y^{a i}`, a real
`tsum` (Mathlib's junk value `0` where it does not converge). -/
noncomputable def moment (k : ℕ) (y : ℝ) : ℝ := ∑' i, (a i : ℝ) ^ k * y ^ a i

/-- **The mean size** `M₁(y)/M₀(y)`: the mean of the size under the masses `y^{a i}/M₀(y)`. JUNK
VALUE: `0` where `M₀(y) = 0`. -/
noncomputable def mean (y : ℝ) : ℝ := moment a 1 y / moment a 0 y

variable {a}

/-- The moment series is the unit-weight Boltzmann moment. -/
theorem moment_eq_boltzmannMoment (k : ℕ) :
    moment a k = Boltzmann.moment (fun _ => 1) a k := by
  funext y
  simp [moment, Boltzmann.moment]

/-- The mean size is the unit-weight Boltzmann mean size. -/
theorem mean_eq_boltzmannMeanSize : mean a = Boltzmann.meanSize (fun _ => 1) a := by
  funext y
  simp [mean, Boltzmann.meanSize, moment_eq_boltzmannMoment]

/-- **Below a point of convergence every moment converges**: if `Σ y^{a i}` converges and
`0 ≤ x < y`, then `Σ (a i)^k·x^{a i}` converges. -/
theorem summable_moment_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : Summable fun i => y ^ a i) (k : ℕ) :
    Summable fun i => (a i : ℝ) ^ k * x ^ a i := by
  simpa using Boltzmann.summable_moment_of_lt (w := fun _ => 1) (fun _ => zero_le_one) hx hxy
    (by simpa using hy) k

/-- Inside the domain of convergence every moment converges. -/
theorem summable_moment {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) (k : ℕ) :
    Summable fun i => (a i : ℝ) ^ k * x ^ a i := by
  obtain ⟨x', hxx', hx'r⟩ := ENNReal.exists_gt_of_ofReal_lt hxr
  exact summable_moment_of_lt hx.le hxx' (hsum x' (hx.trans hxx') hx'r) k

/-- **Term-by-term differentiation**: inside the domain of convergence the moment series `M_k`
has derivative `M_{k+1}(x)/x` at `x`. -/
theorem hasDerivAt_moment {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) (k : ℕ) :
    HasDerivAt (moment a k) (moment a (k + 1) x / x) x := by
  rw [moment_eq_boltzmannMoment, moment_eq_boltzmannMoment]
  exact Boltzmann.hasDerivAt_moment (fun _ => zero_le_one)
    (fun y hy hyr => by simpa using hsum y hy hyr) hx hxr k

/-- The zeroth moment is positive at a positive point of convergence of a nonempty family. -/
theorem moment_zero_pos [Nonempty ι] {y : ℝ} (hy : 0 < y) (hs : Summable fun i => y ^ a i) :
    0 < moment a 0 y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [moment_eq_boltzmannMoment]
  exact Boltzmann.moment_zero_pos (fun _ => zero_le_one) (i := i) one_pos hy (by simpa using hs)

/-- The mean size is nonnegative at a nonnegative argument. -/
theorem mean_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ mean a y := by
  rw [mean_eq_boltzmannMeanSize]
  exact Boltzmann.meanSize_nonneg (fun _ => zero_le_one) hy

/-- **The derivative of the mean size** of a nonempty family, at a point `x` inside the domain of
convergence: `(M₂(x)/x·M₀(x) − M₁(x)·M₁(x)/x)/M₀(x)²`. -/
theorem hasDerivAt_mean [Nonempty ι] {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => y ^ a i)
    {x : ℝ} (hx : 0 < x) (hxr : ENNReal.ofReal x < r) :
    HasDerivAt (mean a)
      ((moment a 2 x / x * moment a 0 x - moment a 1 x * (moment a 1 x / x)) /
        moment a 0 x ^ 2) x := by
  have h0 := moment_zero_pos (a := a) hx (hsum x hx hxr)
  exact (hasDerivAt_moment hsum hx hxr 1).div (hasDerivAt_moment hsum hx hxr 0) h0.ne'

/-- **The mean size of a nonempty family is continuous on the domain of convergence.** -/
theorem continuousOn_mean [Nonempty ι] {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => y ^ a i) :
    ContinuousOn (mean a) {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} :=
  fun _ hx => (hasDerivAt_mean hsum hx.1 hx.2).continuousAt.continuousWithinAt

/-- **The mean size is strictly increasing** on the domain of convergence when two elements have
different sizes: its derivative is the variance of the size divided by the argument. -/
theorem strictMonoOn_mean {r : ℝ≥0∞}
    (hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < r → Summable fun i => y ^ a i)
    {i j : ι} (hij : a i ≠ a j) :
    StrictMonoOn (mean a) {y : ℝ | 0 < y ∧ ENNReal.ofReal y < r} := by
  rw [mean_eq_boltzmannMeanSize]
  exact Boltzmann.strictMonoOn_meanSize (fun _ => zero_le_one)
    (fun y hy hyr => by simpa using hsum y hy hyr) one_pos one_pos hij

end Boltzmann.SizeSeries
