/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PricedGrammars.Classical.InformationTheory.BregmanCentroid -- shake: keep (command)

/-!
# A weighted AM–GM bound for exponentials

The exponential of a convex combination is at most the same convex combination of the
exponentials: `e^{aA+bB} ≤ a e^A + b e^B` for `a, b ≥ 0` with `a + b = 1`. Applied termwise to
a sum of exponentials of linear functionals `K(u) = Σ_τ μ(τ) e^{⟨u, n(τ)⟩}`, it is the step
toward convexity of the finiteness domain of such a sum; that convexity is not stated here.

## Main results

* `Real.exp_add_mul_le_add_mul_exp` — `Real.exp (a * A + b * B) ≤ a * Real.exp A +
  b * Real.exp B` for nonnegative weights `a, b` summing to `1`.

## Modeling decisions

* The bound is stated for real arguments and real weights, with the weights' nonnegativity and
  their sum `1` as explicit hypotheses; it is read off the weighted two-term AM–GM inequality
  applied to `e^A` and `e^B`.

## Scope

* Only the two-term pointwise inequality is proved here. The convexity of the finiteness domain
  of a sum of exponentials of linear functionals is not stated in this module.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.

## Tags

exponential, weighted AM–GM, convexity
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Filter

namespace Real

open InformationTheory (bregmanDiv)

variable {θc : ℝ} {ψ ψ' ψ'' : ℝ → ℝ}

variable {κ : Type*} [Fintype κ] {ι : Type*}

/-- **Weighted AM–GM for exponentials**: the exponential of a convex combination is at most
the same convex combination of the exponentials. -/
theorem exp_add_mul_le_add_mul_exp {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Real.exp (a * A + b * B) ≤ a * Real.exp A + b * Real.exp B := by
  have h1 : Real.exp (a * A) = (Real.exp A) ^ a := by
    rw [← Real.exp_mul]; ring_nf
  have h2 : Real.exp (b * B) = (Real.exp B) ^ b := by
    rw [← Real.exp_mul]; ring_nf
  calc Real.exp (a * A + b * B) = (Real.exp A) ^ a * (Real.exp B) ^ b := by
        rw [Real.exp_add, h1, h2]
    _ ≤ a * Real.exp A + b * Real.exp B :=
        Real.geom_mean_le_arith_mean2_weighted ha hb (Real.exp_pos A).le
          (Real.exp_pos B).le hab

end Real
