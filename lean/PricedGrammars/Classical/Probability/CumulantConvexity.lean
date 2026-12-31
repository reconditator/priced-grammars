/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Tilted

/-!
# Convexity of the cumulant generating function

For a real random variable `X` on a measure space `(Ω, μ)`, let `ψ = cgf X μ` be its cumulant
generating function and `I = interior (integrableExpSet X μ)` the interior of its finiteness
domain. Mathlib proves that `ψ` is analytic on `I` with `ψ′(t)` the mean and `ψ″(t)` the variance
of `X` under the exponentially tilted measure `μ.tilted (t * X ·)`. This file draws the convexity
consequences of the exponential family:

* `ψ` is convex on `I` and `ψ′` is monotone there;
* the tilted variance is strictly positive exactly when `X` is not `μ`-almost everywhere constant,
  and then `ψ` is strictly convex on `I` and `ψ′` (the tilted mean) is strictly increasing.

## Main results

* `ProbabilityTheory.mem_interior_integrableExpSet_of_mem_Ioo`,
  `ProbabilityTheory.zero_mem_interior_integrableExpSet` — an open interval between two points of
  the finiteness domain lies in its interior; a two-sided window `±η` puts `0` in the interior.
* `ProbabilityTheory.hasDerivAt_cgf`, `ProbabilityTheory.hasDerivAt_deriv_cgf` — on `I`,
  `ψ′(t)` is the tilted mean and `ψ″(t)` the tilted variance, as `HasDerivAt` statements.
* `ProbabilityTheory.continuousOn_cgf`, `ProbabilityTheory.continuousOn_deriv_cgf` — continuity
  of `ψ` and `ψ′` on `I`.
* `ProbabilityTheory.variance_pos_of_not_ae_eq_integral` — a square-integrable variable that is
  not almost surely equal to its mean has positive variance (finite measure).
* `ProbabilityTheory.variance_tilted_mul_pos_iff` — the tilted variance at `t ∈ I` is positive
  iff `X` is not `μ`-a.e. constant.
* `ProbabilityTheory.monotoneOn_deriv_cgf`, `ProbabilityTheory.convexOn_cgf` — `ψ′` is monotone
  and `ψ` convex on `I`, with no further hypothesis.
* `ProbabilityTheory.strictMonoOn_deriv_cgf`, `ProbabilityTheory.strictConvexOn_cgf` — when `X`
  is not `μ`-a.e. constant, `ψ′` is strictly increasing and `ψ` strictly convex on `I`.
* `ProbabilityTheory.strictMonoOn_deriv_cgf_of_variance_pos`,
  `ProbabilityTheory.strictConvexOn_cgf_of_variance_pos` — the same on a convex subset `D ⊆ I`
  from positivity of the tilted variance on the interior of `D`.

## Modeling decisions

* `μ` is an arbitrary measure: no finiteness or normalisation is assumed except where the origin is
  claimed to lie in the finiteness domain and in
  `ProbabilityTheory.variance_pos_of_not_ae_eq_integral` (a finite measure in both). For the zero
  measure `ψ` is constant and the non-degeneracy hypothesis `∀ c, ¬ X =ᵐ[μ] fun _ => c` is false, so
  the strict statements are vacuous there, as they should be.
* "Not almost everywhere constant" is stated against `μ` itself. The tilted measures on `I` have
  the same null sets as `μ`, so this is the same condition at every tilt.

## Scope

* Everything is stated on the interior `I` of the finiteness domain. Convexity of `ψ` on the whole
  finiteness domain (Hölder's inequality, including its endpoints) is not proved here, nor is any
  statement about the boundary behaviour of `ψ′` (steepness).
* Real-valued `X` only; no multivariate cumulant generating function.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9 (1986),
  Theorem 2.2.
* O. Barndorff-Nielsen, *Information and Exponential Families in Statistical Theory*, Wiley
  (1978).

## Tags

cumulant generating function, exponential family, tilted measure, convexity, variance
-/

@[expose] public section

open MeasureTheory Filter Set

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}

/-! ### The finiteness domain -/

/-- Any point strictly between two points of the finiteness domain is an interior point of it. -/
theorem mem_interior_integrableExpSet_of_mem_Ioo {a b : ℝ} (ha : a ∈ integrableExpSet X μ)
    (hb : b ∈ integrableExpSet X μ) (ht : t ∈ Ioo a b) :
    t ∈ interior (integrableExpSet X μ) := by
  refine interior_maximal (fun x hx => ?_) isOpen_Ioo ht
  refine convex_integrableExpSet.segment_subset ha hb ?_
  rw [segment_eq_Icc (hx.1.trans hx.2).le]
  exact ⟨hx.1.le, hx.2.le⟩

/-- The origin lies in the finiteness domain of every finite measure. -/
theorem zero_mem_integrableExpSet [IsFiniteMeasure μ] : (0 : ℝ) ∈ integrableExpSet X μ := by
  change Integrable (fun ω => Real.exp (0 * X ω)) μ
  simp

/-- A two-sided window `±η` in the finiteness domain puts the origin in its interior. -/
theorem zero_mem_interior_integrableExpSet {η : ℝ} (hη : 0 < η)
    (hpos : η ∈ integrableExpSet X μ) (hneg : -η ∈ integrableExpSet X μ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
  mem_interior_integrableExpSet_of_mem_Ioo hneg hpos ⟨by linarith, hη⟩

/-! ### The two derivatives -/

/-- **First derivative.** On the interior of the finiteness domain the cumulant generating
function has derivative the mean of `X` under the tilted measure. -/
theorem hasDerivAt_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (cgf X μ) (∫ ω, X ω ∂(μ.tilted (t * X ·))) t := by
  rw [integral_tilted_mul_self ht]
  exact (analyticAt_cgf ht).differentiableAt.hasDerivAt

/-- **Second derivative.** On the interior of the finiteness domain the derivative of the
cumulant generating function has derivative the variance of `X` under the tilted measure. -/
theorem hasDerivAt_deriv_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (deriv (cgf X μ)) Var[X; μ.tilted (t * X ·)] t := by
  rw [variance_tilted_mul ht, iteratedDeriv_succ, iteratedDeriv_one]
  exact (analyticAt_cgf ht).deriv.differentiableAt.hasDerivAt

/-- The cumulant generating function is continuous on the interior of the finiteness domain. -/
theorem continuousOn_cgf : ContinuousOn (cgf X μ) (interior (integrableExpSet X μ)) :=
  analyticOn_cgf.continuousOn

/-- The derivative of the cumulant generating function is continuous on the interior of the
finiteness domain. -/
theorem continuousOn_deriv_cgf :
    ContinuousOn (deriv (cgf X μ)) (interior (integrableExpSet X μ)) := fun _ hx =>
  (hasDerivAt_deriv_cgf hx).continuousAt.continuousWithinAt

/-! ### Positivity of the tilted variance -/

/-- A square-integrable random variable that is not almost surely equal to its mean has strictly
positive variance, under a finite measure. -/
theorem variance_pos_of_not_ae_eq_integral {ν : Measure Ω} [IsFiniteMeasure ν]
    (hX : MemLp X 2 ν) (h : ¬ X =ᵐ[ν] fun _ => ν[X]) : 0 < Var[X; ν] :=
  (variance_nonneg X ν).lt_of_ne fun h0 => h (ae_eq_integral_of_variance_eq_zero hX h0.symm)

/-- At a tilt in the interior of the finiteness domain, a variable that is not `μ`-a.e. constant
has strictly positive tilted variance. -/
theorem variance_tilted_mul_pos (ht : t ∈ interior (integrableExpSet X μ))
    (hX : ∀ c : ℝ, ¬ X =ᵐ[μ] fun _ => c) : 0 < Var[X; μ.tilted (t * X ·)] := by
  refine variance_pos_of_not_ae_eq_integral (memLp_tilted_mul ht 2) fun h => ?_
  exact hX _ ((absolutelyContinuous_tilted
    (interior_subset (s := integrableExpSet X μ) ht)).ae_eq h)

/-- **Non-degeneracy of the exponential family.** At a tilt in the interior of the finiteness
domain, the tilted variance — the second derivative of the cumulant generating function — is
strictly positive exactly when `X` is not `μ`-almost everywhere constant. -/
theorem variance_tilted_mul_pos_iff (ht : t ∈ interior (integrableExpSet X μ)) :
    0 < Var[X; μ.tilted (t * X ·)] ↔ ∀ c : ℝ, ¬ X =ᵐ[μ] fun _ => c := by
  refine ⟨fun h c hc => h.ne' ?_, variance_tilted_mul_pos ht⟩
  rw [variance_congr ((tilted_absolutelyContinuous μ _).ae_eq hc)]
  rcases eq_zero_or_isProbabilityMeasure (μ.tilted (t * X ·)) with h0 | _
  · simp [h0, variance]
  · simp [variance, evariance]

/-! ### Convexity -/

/-- **The tilted mean is monotone**: the derivative of the cumulant generating function is
monotone on the interior of the finiteness domain. -/
theorem monotoneOn_deriv_cgf :
    MonotoneOn (deriv (cgf X μ)) (interior (integrableExpSet X μ)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => Var[X; μ.tilted (x * X ·)])
    convex_integrableExpSet.interior continuousOn_deriv_cgf (fun x hx => ?_)
    fun x _ => variance_nonneg _ _
  rw [interior_interior] at hx
  exact (hasDerivAt_deriv_cgf hx).hasDerivWithinAt

/-- **Convexity of the cumulant generating function** on the interior of the finiteness domain. -/
theorem convexOn_cgf : ConvexOn ℝ (interior (integrableExpSet X μ)) (cgf X μ) := by
  refine MonotoneOn.convexOn_of_deriv convex_integrableExpSet.interior continuousOn_cgf
    (fun x hx => ?_) ?_
  · rw [interior_interior] at hx
    exact (analyticAt_cgf hx).differentiableAt.differentiableWithinAt
  · rw [interior_interior]
    exact monotoneOn_deriv_cgf

/-- **The tilted mean is strictly increasing** on a convex subset `D` of the interior of the
finiteness domain on whose interior the tilted variance does not vanish. -/
theorem strictMonoOn_deriv_cgf_of_variance_pos {D : Set ℝ} (hD : Convex ℝ D)
    (hsub : D ⊆ interior (integrableExpSet X μ))
    (hpos : ∀ x ∈ interior D, 0 < Var[X; μ.tilted (x * X ·)]) :
    StrictMonoOn (deriv (cgf X μ)) D :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => Var[X; μ.tilted (x * X ·)]) hD
    (continuousOn_deriv_cgf.mono hsub)
    (fun _ hx => (hasDerivAt_deriv_cgf (hsub (interior_subset hx))).hasDerivWithinAt) hpos

/-- **Strict convexity of the cumulant generating function** on a convex subset `D` of the
interior of the finiteness domain on whose interior the tilted variance does not vanish. -/
theorem strictConvexOn_cgf_of_variance_pos {D : Set ℝ} (hD : Convex ℝ D)
    (hsub : D ⊆ interior (integrableExpSet X μ))
    (hpos : ∀ x ∈ interior D, 0 < Var[X; μ.tilted (x * X ·)]) :
    StrictConvexOn ℝ D (cgf X μ) :=
  StrictMonoOn.strictConvexOn_of_deriv hD (continuousOn_cgf.mono hsub)
    (strictMonoOn_deriv_cgf_of_variance_pos hD.interior (interior_subset.trans hsub)
      fun x hx => hpos x (by rwa [interior_interior] at hx))

/-- **The tilted mean is strictly increasing** on the interior of the finiteness domain when `X`
is not `μ`-almost everywhere constant. -/
theorem strictMonoOn_deriv_cgf (hX : ∀ c : ℝ, ¬ X =ᵐ[μ] fun _ => c) :
    StrictMonoOn (deriv (cgf X μ)) (interior (integrableExpSet X μ)) :=
  strictMonoOn_deriv_cgf_of_variance_pos convex_integrableExpSet.interior subset_rfl
    fun _ hx => variance_tilted_mul_pos (interior_subset hx) hX

/-- **Strict convexity of the cumulant generating function** on the interior of the finiteness
domain when `X` is not `μ`-almost everywhere constant. -/
theorem strictConvexOn_cgf (hX : ∀ c : ℝ, ¬ X =ᵐ[μ] fun _ => c) :
    StrictConvexOn ℝ (interior (integrableExpSet X μ)) (cgf X μ) :=
  strictConvexOn_cgf_of_variance_pos convex_integrableExpSet.interior subset_rfl
    fun _ hx => variance_tilted_mul_pos (interior_subset hx) hX

end ProbabilityTheory
