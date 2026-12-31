/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw

/-!
# A law on derivations given pointwise

A measure on the (countable, discrete) type of finite derivations from a rule can be given by its
mass at every single derivation: for `f : G.Derivation s → ℝ≥0∞`, the measure
`Measure.sum (fun τ => f τ • Measure.dirac τ)` gives `{τ}` the mass `f τ` (Mathlib's
`MeasureTheory.Measure.sum_smul_dirac_singleton`) and has total mass `∑' τ, f τ`. Laws built this
way need no subcriticality: they are defined at every assignment of masses, for instance the law
of a supercritical law's derivations given that they finish. When the masses are the
likelihoods `Derivation.prob Q` of a proper subcritical law `Q`, the measure is the derivation
law `Skeleton.derivationMeasure` of `Q`.

## Main results

* `Skeleton.sum_smul_dirac_univ` — the total mass of a pointwise law is the sum of its masses.
* `Skeleton.isProbabilityMeasure_sum_smul_dirac` — a pointwise law whose masses sum to one is a
  probability measure.
* `Skeleton.derivationMeasure_eq_sum_smul_dirac` — at a proper subcritical law `Q`, the
  derivation law of `Q` from a rule is the pointwise law of the likelihoods
  `ENNReal.ofReal (τ.prob Q)`.

## Modeling decisions

* Masses are in `ℝ≥0∞`; a real likelihood enters through `ENNReal.ofReal`.
* The σ-algebra on derivations is the discrete one, so a measure is determined by its singleton
  masses (`MeasureTheory.Measure.ext_of_singleton`).

## Scope

* The identification with `Skeleton.derivationMeasure` is stated only at a subcritical law: the
  library's derivation law is defined through the rows law and reads only subcritical rows.
  At a critical or supercritical law the pointwise law is the object; nothing here compares it
  with another measure there.

## Tags

derivation law, pointwise law, Dirac masses
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-- **The total mass of a pointwise law** on derivations is the sum of its masses. -/
theorem sum_smul_dirac_univ (f : G.Derivation s → ℝ≥0∞) :
    (Measure.sum fun τ : G.Derivation s => f τ • Measure.dirac τ) Set.univ = ∑' τ, f τ := by
  simp [Measure.sum_apply _ MeasurableSet.univ]

/-- **A pointwise law of total mass one is a probability measure.** -/
theorem isProbabilityMeasure_sum_smul_dirac {f : G.Derivation s → ℝ≥0∞} (hf : ∑' τ, f τ = 1) :
    IsProbabilityMeasure (Measure.sum fun τ : G.Derivation s => f τ • Measure.dirac τ) :=
  ⟨(sum_smul_dirac_univ f).trans hf⟩

/-- **The derivation law of a proper subcritical law is pointwise**: it is the sum of the Dirac
masses at the finite derivations from the rule, weighted by their likelihoods. -/
theorem derivationMeasure_eq_sum_smul_dirac [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.derivationMeasure Q hQ s =
      Measure.sum fun τ : G.Derivation s => ENNReal.ofReal (τ.prob Q) • Measure.dirac τ := by
  refine Measure.ext_of_singleton fun τ => ?_
  rw [Measure.sum_smul_dirac_singleton, RootConditioning.derivationMeasure_singleton G hQ hsub]

end Skeleton

end PricedGrammars
