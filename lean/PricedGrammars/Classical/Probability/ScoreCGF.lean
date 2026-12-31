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
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import PricedGrammars.Classical.Probability.CumulantConvexity

/-!
# The cumulant generating function of a score, read through its tilted law

A real observable `X` — a *score* — is carried on a measure space, and the
exponential family it generates is indexed by a tilt parameter `t`:

    `tiltedLaw P X t = P.tilted (fun ω => t · X ω)`,

the law with density proportional to `e^{t·X}`. The finiteness domain of the
family is `integrableExpSet X P`, and on the interior of that set the cumulant
generating function `ψ = cgf X P` is analytic with

    `ψ′(t) = E_t[X]`,   `ψ″(t) = Var_t[X]`.

The calculus of `ψ` — where the interior is, the two derivatives in
`HasDerivAt` form, continuity, positivity of the tilted variance, convexity and
strict convexity — is the module
`PricedGrammars.Classical.Probability.CumulantConvexity`, stated on
Mathlib's `Measure.tilted`. This file names the tilted law `tiltedLaw` and restates the two
derivative identities through it: `ψ′` is the tilted mean and `ψ″` the tilted variance, as
`HasDerivAt` facts. Strict convexity is in that module and not restated here: for a score that
is not a.e. constant, `ψ′` is strictly increasing and `ψ` strictly convex on the whole finiteness
interior (`ProbabilityTheory.strictMonoOn_deriv_cgf`, `ProbabilityTheory.strictConvexOn_cgf`),
and on a convex subset of it on whose interior the tilted variance is positive
(`ProbabilityTheory.strictMonoOn_deriv_cgf_of_variance_pos`,
`ProbabilityTheory.strictConvexOn_cgf_of_variance_pos`).

## Main definitions

* `ProbabilityTheory.tiltedLaw`: the law with density proportional to
  `e^{t·X}` where `e^{t·X}` is integrable (Mathlib's `Measure.tilted`, the zero measure
  otherwise).

## Main results

* `ProbabilityTheory.hasDerivAt_cgf_tiltedLaw`, `ProbabilityTheory.hasDerivAt_deriv_cgf_tiltedLaw`:
  the two derivative identities `ψ′ = E_t[X]` and `ψ″ = Var_t[X]` in `HasDerivAt` form, on the
  finiteness interior, read through `tiltedLaw` (the identities on `Measure.tilted`,
  `ProbabilityTheory.hasDerivAt_cgf` and `ProbabilityTheory.hasDerivAt_deriv_cgf`, are proved in
  `PricedGrammars.Classical.Probability.CumulantConvexity`).

## Modeling decisions

* `tiltedLaw P X t` is by definition `P.tilted (t * X ·)`, so every result
  here is the corresponding statement of
  `PricedGrammars.Classical.Probability.CumulantConvexity` read through that name.
* Everything is stated for an arbitrary measure; no probability normalization is used.

## Scope

* All statements live on the interior of the finiteness domain; the endpoints are not treated.

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9 (1986).
* O. Barndorff-Nielsen, *Information and Exponential Families in Statistical Theory*, Wiley (1978).

## Tags

cumulant generating function, exponential family, tilted measure, strict convexity
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {t : ℝ}

/-! ### The tilted family -/

/-- **The tilted law** at tilt `t`: the law with density proportional to
`e^{t·X}` when `e^{t·X}` is integrable; otherwise `Measure.tilted` returns the zero measure. -/
noncomputable def tiltedLaw (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) : Measure Ω :=
  P.tilted fun ω => t * X ω

/-! ### The tilted family read through `tiltedLaw` -/

/-- **First derivative.** On the interior of the finiteness domain the cumulant
generating function is differentiable, with derivative the tilted mean of the
score (`ProbabilityTheory.hasDerivAt_cgf` read through `tiltedLaw`). -/
theorem hasDerivAt_cgf_tiltedLaw (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X P)) :
    HasDerivAt (ProbabilityTheory.cgf X P) (∫ ω, X ω ∂(tiltedLaw P X t)) t :=
  ProbabilityTheory.hasDerivAt_cgf ht

/-- **Second derivative.** On the interior of the finiteness domain the
derivative of the cumulant generating function is itself differentiable, with
derivative the tilted variance of the score
(`ProbabilityTheory.hasDerivAt_deriv_cgf` read through `tiltedLaw`). -/
theorem hasDerivAt_deriv_cgf_tiltedLaw
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X P)) :
    HasDerivAt (deriv (ProbabilityTheory.cgf X P))
      (ProbabilityTheory.variance X (tiltedLaw P X t)) t :=
  ProbabilityTheory.hasDerivAt_deriv_cgf ht

end ProbabilityTheory
