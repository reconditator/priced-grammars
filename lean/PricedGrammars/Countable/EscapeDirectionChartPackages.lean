/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EscapeDirections

/-!
# The harmonic cone of a law, its escape measures and the transform: the statement whole

At a charge positive on every production, a proper law `Q` of finite expected charge `y` and a
rule `s` from which its mean matrix `M_Q` reaches every rule, this module states in one theorem
the three readings of the harmonic cone of `M_Q` proved beside its objects: the cone as the finite
measures carried by the minimal Martin boundary at the point reference `s`; the escape measure of
each finite harmonic function as the measure that represents it; and the transform of `M_Q` by
`y`, substochastic with finite Green kernel, whose Martin compactification is that of `M_Q`,
boundary onto boundary and minimal boundary onto minimal boundary, with the cone read through it.

## Main results

* `CountableSkeleton.harmonicCone_martinRepresentation_escapeMeasure_doobTransform` — positive
  charge, a proper law of finite expected charge, reach from `s`: the conjunction of
  `CountableSkeleton.harmonicCone_martinRepresentation`, the representation by the escape measure
  (`CountableSkeleton.escapeMeasure_represents`) for every finite harmonic function, and
  `CountableSkeleton.harmonicCone_martinRepresentation_doobTransform`.

## Modeling decisions

* **Packaging.** The theorem is the conjunction of statements proved beside their objects, in the
  order of the sentence it states; its hypotheses are the union of what they use. The finite
  tree-law visitation from `s` that the escape measure's statement takes is given by the positive
  charge and the finite expected charge (`CountableSkeleton.treeLawVisitation_ne_top`), so it is no
  hypothesis here.

## Scope

* Reach from one rule is assumed; when no rule reaches every rule nothing is claimed here.
* The statement is at a charge positive on every production; the cone and the escape measure at
  a finite tree-law visitation and any row function are
  `CountableSkeleton.harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top` and
  `CountableSkeleton.escapeMeasure_represents`.

## References

R. S. Martin, *Minimal positive harmonic functions*, Trans. Amer. Math. Soc. 49 (1941) 137–172;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

countable skeleton, harmonic cone, minimal Martin boundary, escape measure, Doob transform,
expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open NonnegKernel (MartinCompactification martinKernelAt martinBoundary minimalMartinBoundary)
open NonnegKernel.MartinCompactification (ofIndex)

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-- **The harmonic cone of a law as measures on its minimal Martin boundary, its escape measures,
and the transform by the expected charge**: at a charge positive on every production, a proper law
`Q` of finite expected charge `y` and a rule `s` from which `M_Q` reaches every rule: (i) the finite
nonnegative harmonic functions of `M_Q` correspond one to one, additively and homogeneously, to the
finite measures carried by the minimal Martin boundary at `Pi.single s 1`, by
`ν ↦ (R ↦ ∫⁻ ξ, Mk(R, ξ) ∂ν)`, the mass of the measure being the value at `s`; (ii) the escape
measure of every finite harmonic function `𝔥` is finite, carried by the minimal boundary, of mass
`𝔥(s)`, and represents `𝔥`; (iii) the transform of `M_Q` by `y` is substochastic with a finite Green
kernel, a homeomorphism of the compactifications fixes the rules, maps boundary onto boundary and
minimal boundary onto minimal boundary and divides the kernel by `y`, and
`ν ↦ y·∫⁻ K^y(·, η) ∂ν` maps the finite measures on the transform's minimal boundary onto the cone,
the mass of such a measure being `y(s)·∫⁻ K^y(s, η) ∂ν`. -/
theorem harmonicCone_martinRepresentation_escapeMeasure_doobTransform [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows)
    {s : V} (hs : ∀ R, (G.meanMatrix Q.rows).green s R ≠ 0) :
    (Set.BijOn
      (fun (ν : Measure (MartinCompactification (G.meanMatrix Q.rows) (Pi.single s 1))) R =>
        ∫⁻ ξ, martinKernelAt R ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧
        ν (minimalMartinBoundary (G.meanMatrix Q.rows) (Pi.single s 1))ᶜ = 0}
      {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification (G.meanMatrix Q.rows) (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt R ξ ∂ν + ∫⁻ ξ, martinKernelAt R ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification (G.meanMatrix Q.rows) (Pi.single s 1)))
      (R : V), ∫⁻ ξ, martinKernelAt R ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt R ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification (G.meanMatrix Q.rows) (Pi.single s 1)),
      ν (minimalMartinBoundary (G.meanMatrix Q.rows) (Pi.single s 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν) ∧
    (∀ 𝔥 : V → ℝ≥0∞, (G.meanMatrix Q.rows).IsHarmonic 𝔥 → (∀ R, 𝔥 R ≠ ⊤) →
      IsFiniteMeasure (G.escapeMeasure Q.rows s 𝔥) ∧
        G.escapeMeasure Q.rows s 𝔥
          (minimalMartinBoundary (G.meanMatrix Q.rows) (Pi.single s 1))ᶜ = 0 ∧
        G.escapeMeasure Q.rows s 𝔥 Set.univ = 𝔥 s ∧
        ∀ R, 𝔥 R = ∫⁻ ξ, martinKernelAt R ξ ∂(G.escapeMeasure Q.rows s 𝔥)) ∧
    (NonnegKernel.IsSubstochastic
        ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows)) ∧
    (∀ R S, ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows)).green R S ≠ ⊤) ∧
    (∃ Φ : MartinCompactification (G.meanMatrix Q.rows) (Pi.single s 1) ≃ₜ
        MartinCompactification ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
          (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o),
      (∀ R, Φ (ofIndex (G.meanMatrix Q.rows) (Pi.single s 1) R) = ofIndex _ _ R) ∧
      Φ '' martinBoundary (G.meanMatrix Q.rows) (Pi.single s 1) =
        martinBoundary ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
          (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o) ∧
      Φ '' minimalMartinBoundary (G.meanMatrix Q.rows) (Pi.single s 1) =
        minimalMartinBoundary
          ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
          (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o) ∧
      ∀ R ξ, martinKernelAt R (Φ ξ) = martinKernelAt R ξ / G.expectedCharge γ Q.rows R) ∧
    Set.BijOn (fun (ν : Measure (MartinCompactification
        ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
        (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o))) R =>
        G.expectedCharge γ Q.rows R * ∫⁻ η, martinKernelAt R η ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary
        ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
        (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o))ᶜ = 0}
      {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    ∀ ν : Measure (MartinCompactification
        ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
        (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o)),
      ν (minimalMartinBoundary
        ((G.meanMatrix Q.rows).doobTransform (G.expectedCharge γ Q.rows))
        (fun o => (Pi.single s 1 : V → ℝ≥0∞) o * G.expectedCharge γ Q.rows o))ᶜ = 0 →
      ν Set.univ = G.expectedCharge γ Q.rows s * ∫⁻ η, martinKernelAt s η ∂ν) :=
  ⟨harmonicCone_martinRepresentation hγ hQ hs,
    fun _ hh hfin => escapeMeasure_represents hs (treeLawVisitation_ne_top hγ hQ s) hh hfin,
    harmonicCone_martinRepresentation_doobTransform hγ hQ hs⟩

end CountableSkeleton

end PricedGrammars
