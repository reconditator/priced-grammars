/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.MartinRepresentation
import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundaryDoobTransform
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.PositiveChargeOutput
import PricedGrammars.Countable.ProfileStopEscape
import PricedGrammars.Countable.SpinePath
import PricedGrammars.Countable.SpineRootChoice

/-!
# The harmonic cone of a law as measures on the minimal Martin boundary

Let `γ` be a charge positive on every production, `Q` a proper law of finite expected charge
`y = Γ̄^γ_Q`, `M_Q` its mean matrix, and `s` a rule from which the mean matrix reaches every rule
(`Gr_Q(s, R) ≠ 0` for every `R`). The point mass at `s` is then a Martin reference of `M_Q`: the
tree-law visitation of `s` is nonzero by reach and finite because `Gr_Q(s, R)·d(R) ≤ y(s)` with the
charge per node `d(R)` positive. The finite nonnegative `M_Q`-harmonic functions are then exactly
the functions `R ↦ ∫⁻ ξ, Mk(R, ξ) ∂ν`, `Mk` the extended Martin kernel of `M_Q` at `s`, for `ν` a
finite measure carried by the minimal Martin boundary of `M_Q` at `s`; the measure is unique, the
map is additive and homogeneous, and the mass of `ν` is the value of the function at `s`. The same
cone is the finite measures on the minimal Martin boundary of the transform of `M_Q` by the expected
charge, a substochastic kernel with a finite Green kernel whose Martin compactification is
homeomorphic to that of `M_Q`, boundary onto boundary and minimal boundary onto minimal boundary. At
a solved charge `x` of a closed share profile the cone of the mean matrix of the pricing output at
`x` is represented on its own minimal Martin boundary in the same way, when that matrix reaches
every rule from `s`. The measure that represents a function `𝔥` of the cone is named
`CountableSkeleton.escapeMeasure`.

## Main definitions

* `CountableSkeleton.escapeMeasure G Q s 𝔥` — the escape measure of `𝔥` seen from `s`: the
  representing measure of `𝔥` at the point reference `Pi.single s 1` of the mean matrix of `Q`.

## Main results

* `CountableSkeleton.treeLawVisitation_ne_top`,
  `CountableSkeleton.IsSolvedCharge.treeLawVisitation_ne_top` — the tree-law visitation of the mean
  matrix is finite at a positive charge for a law of finite expected charge, and for the pricing
  output at a solved charge of a closed share profile.
* `CountableSkeleton.harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top` — any row
  function and a rule `s` with tree-law visitation from `s` nonzero and finite at every rule: the
  cone isomorphism at `Pi.single s 1`, additive and homogeneous, the mass of a measure being the
  value at `s`.
* `CountableSkeleton.harmonicCone_martinRepresentation` — positive charge, a proper law of finite
  expected charge, reach from `s`: the same.
* `CountableSkeleton.harmonicCone_martinRepresentation_doobTransform` — positive charge, a proper
  law of finite expected charge, reach from `s`: the transform by the expected charge is
  substochastic with a finite Green kernel; its compactification at `Pi.single s 1 · y` is
  homeomorphic to that of the mean matrix at `Pi.single s 1`, fixing the rules, boundary onto
  boundary, minimal boundary onto minimal boundary; and `ν ↦ (R ↦ y R * ∫⁻ η, K^y(R, η) ∂ν)` maps
  the finite measures on its minimal boundary one to one onto the finite harmonic functions of the
  mean matrix, the mass of `ν` being the value at `s`.
* `CountableSkeleton.harmonicCone_martinRepresentation_of_isIrreducible`,
  `CountableSkeleton.harmonicCone_martinRepresentation_doobTransform_of_isIrreducible` — with an
  irreducible mean matrix, at any rule.
* `CountableSkeleton.IsSolvedCharge.harmonicCone_martinRepresentation`,
  `CountableSkeleton.IsSolvedCharge.harmonicCone_martinRepresentation_of_isIrreducible` — positive
  charge, a solved charge of a closed share profile: the cone of the mean matrix of the pricing
  output, under reach from `s` or irreducibility.
* `CountableSkeleton.escapeMeasure_represents`, `CountableSkeleton.escapeMeasure_eq_of_eq_lintegral`
  — tree-law visitation from `s` nonzero and finite: for `𝔥` harmonic and finite the escape measure
  is finite, carried by the minimal Martin boundary, of mass `𝔥 s`, and represents `𝔥`; it is the
  only finite measure carried by the minimal boundary that does.
  `CountableSkeleton.IsSolvedCharge.escapeMeasure_harmonicPart_represents` — the same, at a positive
  charge and under reach from `s`, for the harmonic part at a solved charge of a closed share
  profile.

## Modeling decisions

* **The point reference.** The Martin objects are taken at the reference `Pi.single s 1`, the
  point mass at a rule `s` from which the mean matrix reaches every rule; reach is stated as
  `Gr_Q(s, R) ≠ 0` for every `R`. The rules are then countable
  (`CountableSkeleton.countable_of_forall_treeLawVisitation_ne_zero`), which the classical
  theorems take as a hypothesis; no countability is assumed. An irreducible mean matrix reaches
  every rule from every rule.
* **The tree-law visitation.** The point mass at `s` is a Martin reference exactly when the tree-law
  visitation of `s` is nonzero and finite; the finiteness is derived from the pricing hypotheses (a
  positive charge, with a finite expected charge or with a solved charge of a closed share profile).
* **The transform.** The transform is `M_Q^y R S = M_Q(R, S)·y(S)/y(R)`, `y` the expected charge;
  its compactification is taken at the matched reference `Pi.single s 1 · y`, the image of the
  point reference under the transform, so that the homeomorphism of the compactifications divides
  the extended kernel by `y` and the masses of the two measures agree.
* **The escape measure is total.** `escapeMeasure` is the representing measure where `𝔥` is
  excessive and finite and the zero measure elsewhere; its theorems take `𝔥` harmonic and finite.
* The cone is the set of `M_Q`-harmonic functions finite at every rule; under reach from `s`
  finiteness at `s` is equivalent (`NonnegKernel.IsExcessive.forall_ne_top_iff`).

## Scope

* Reach from one rule is assumed; when no rule reaches every rule, no point reference exists and
  nothing is claimed here.
* Only the cone of finite harmonic functions is represented; excessive functions are not treated.
* The path of the spine, its convergence to the boundary and the law of its limit are not treated
  here.
* A law of infinite expected charge is treated only through
  `CountableSkeleton.harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top`, which asks the
  tree-law visitation of `s` to be finite.

## References

R. S. Martin, *Minimal positive harmonic functions*, Trans. Amer. Math. Soc. 49 (1941) 137–172;
J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

countable skeleton, mean matrix, harmonic cone, minimal Martin boundary, Martin compactification,
Poisson–Martin representation, Doob transform, expected charge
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

/-! ### The finite tree-law visitation -/

/-- **The tree-law visitation of a law of finite expected charge is finite**: at a charge positive
on every production, `Gr_Q(R, S)` is finite for every pair of rules. -/
theorem treeLawVisitation_ne_top (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) (R S : V) :
    (G.meanMatrix Q.rows).green R S ≠ ⊤ := by
  intro htop
  have h := treeLawVisitation_mul_chargePerNode_le_expectedCharge γ Q.rows R S
  rw [htop, ENNReal.top_mul (chargePerNode_pos hγ Q S).ne'] at h
  exact hQ R (top_le_iff.mp h)

/-- **The tree-law visitation of the pricing output is finite**: at a charge positive on every
production and a solved charge of a closed share profile, the tree-law visitation of the mean matrix
of the pricing output is finite for every pair of rules. -/
theorem IsSolvedCharge.treeLawVisitation_ne_top {sp : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp)
    (hx : G.IsSolvedCharge γ sp x) (R S : V) :
    (G.meanMatrix (G.pricingOutput γ sp x)).green R S ≠ ⊤ := by
  have hQ : G.HasFiniteExpectedCharge γ hx.pricedLaw.rows := fun R => by
    rw [hx.pricedLaw_rows]
    exact (hx.expectedCharge_pos_ne_top hγ hm R).2
  have h := CountableSkeleton.treeLawVisitation_ne_top hγ hQ R S
  rwa [hx.pricedLaw_rows] at h

/-! ### The cone at a point reference -/

/-- **The cone of a mean matrix as measures on its minimal Martin boundary**, from a rule `s` whose
tree-law visitation is nonzero and finite at every rule (any row function): `ν ↦ (R ↦ ∫⁻ ξ, Mk(R, ξ)
∂ν)`, `Mk` the extended Martin kernel at `Pi.single s 1`, is a bijection from the finite measures
carried by the minimal Martin boundary onto the finite harmonic functions; it is additive and
homogeneous; the mass of a measure carried by the minimal boundary is the value at `s` of what it
represents. -/
theorem harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top [DecidableEq V]
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : V} (hs : ∀ R, (G.meanMatrix Q).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix Q).green s R ≠ ⊤) :
    Set.BijOn (fun (ν : Measure (MartinCompactification (G.meanMatrix Q) (Pi.single s 1))) R =>
        ∫⁻ ξ, martinKernelAt R ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary (G.meanMatrix Q) (Pi.single s 1))ᶜ = 0}
      {𝔥 | (G.meanMatrix Q).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification (G.meanMatrix Q) (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt R ξ ∂ν + ∫⁻ ξ, martinKernelAt R ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification (G.meanMatrix Q) (Pi.single s 1)))
      (R : V), ∫⁻ ξ, martinKernelAt R ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt R ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification (G.meanMatrix Q) (Pi.single s 1)),
      ν (minimalMartinBoundary (G.meanMatrix Q) (Pi.single s 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν := by
  have := G.countable_of_forall_treeLawVisitation_ne_zero Q hs
  refine ⟨NonnegKernel.martinRepresentation_bijOn_single
      (fun R => (NonnegKernel.green_apply_ne_zero_iff _ s R).1 (hs R)) ht,
    fun ν ν' R => lintegral_add_measure _ ν ν', fun c ν R => lintegral_smul_measure c _,
    fun ν hν => NonnegKernel.measure_univ_eq_lintegral_single hν⟩

/-- **The cone of a law's mean matrix as measures on its minimal Martin boundary** (the
Poisson–Martin representation at a rule reaching every rule): at a charge positive on every
production, for a proper law of finite expected charge whose mean matrix reaches every rule from
`s`, the finite nonnegative harmonic functions of the mean matrix correspond one to one, additively
and homogeneously, to the finite measures carried by the minimal Martin boundary at
`Pi.single s 1`, by `ν ↦ (R ↦ ∫⁻ ξ, Mk(R, ξ) ∂ν)`; the mass of the measure is the value at `s`. -/
theorem harmonicCone_martinRepresentation [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows) {s : V}
    (hs : ∀ R, (G.meanMatrix Q.rows).green s R ≠ 0) :
    Set.BijOn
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
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν :=
  harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top Q.rows hs
    (treeLawVisitation_ne_top hγ hQ s)

/-- **The cone at an irreducible mean matrix**: the conclusion of
`CountableSkeleton.harmonicCone_martinRepresentation` at every rule `s`. Here `γ` is a positive
charge and the expected charge of `Q` is finite. -/
theorem harmonicCone_martinRepresentation_of_isIrreducible [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (s : V) :
    Set.BijOn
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
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν :=
  harmonicCone_martinRepresentation hγ hQ fun R =>
    (NonnegKernel.green_apply_ne_zero_iff _ s R).2 (hK s R).to_reflTransGen

/-- **The cone of the pricing output's mean matrix as measures on its minimal Martin boundary**:
at a charge positive on every production and a solved charge `x` of a closed share profile, when
the mean matrix of the pricing output at `x` reaches every rule from `s`, the conclusion of
`CountableSkeleton.harmonicCone_martinRepresentation` for that mean matrix. -/
theorem IsSolvedCharge.harmonicCone_martinRepresentation [DecidableEq V]
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    Set.BijOn (fun (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) R => ∫⁻ ξ, martinKernelAt R ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧
        ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0}
      {𝔥 | (G.meanMatrix (G.pricingOutput γ sp x)).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt R ξ ∂ν + ∫⁻ ξ, martinKernelAt R ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt R ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1)),
      ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν :=
  harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top _ hs
    (hx.treeLawVisitation_ne_top hγ hm s)

/-- **The cone of the pricing output's mean matrix when it is irreducible**: the conclusion of
`CountableSkeleton.IsSolvedCharge.harmonicCone_martinRepresentation` at every rule `s`. Here `γ` is
a positive charge, `sp` is a closed share profile and `x` is a solved charge at `sp`. -/
theorem IsSolvedCharge.harmonicCone_martinRepresentation_of_isIrreducible [DecidableEq V]
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    (hK : (G.meanMatrix (G.pricingOutput γ sp x)).IsIrreducible) (s : V) :
    Set.BijOn (fun (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) R => ∫⁻ ξ, martinKernelAt R ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧
        ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0}
      {𝔥 | (G.meanMatrix (G.pricingOutput γ sp x)).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt R ξ ∂ν + ∫⁻ ξ, martinKernelAt R ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt R ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1)),
      ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν :=
  hx.harmonicCone_martinRepresentation hγ hm fun R =>
    (NonnegKernel.green_apply_ne_zero_iff _ s R).2 (hK s R).to_reflTransGen

/-! ### The cone through the transform by the expected charge -/

/-- **The cone as measures on the minimal Martin boundary of the transformed chain**: at a charge
positive on every production, for a proper law of finite expected charge `y` whose mean matrix
reaches every rule from `s`, the transform of the mean matrix by `y` is substochastic with a finite
Green kernel; its Martin compactification at `Pi.single s 1 · y` is homeomorphic to that of the
mean matrix at `Pi.single s 1` by a map fixing the rules, carrying the boundary onto the boundary
and the minimal boundary onto the minimal boundary, and dividing the extended kernel by `y`; and
`ν ↦ (R ↦ y R * ∫⁻ η, K^y(R, η) ∂ν)` is a bijection from the finite measures carried by the
minimal boundary of the transform onto the finite harmonic functions of the mean matrix, the mass
of the measure being the value at `s` of the function. -/
theorem harmonicCone_martinRepresentation_doobTransform [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows)
    {s : V} (hs : ∀ R, (G.meanMatrix Q.rows).green s R ≠ 0) :
    NonnegKernel.IsSubstochastic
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
      ν Set.univ = G.expectedCharge γ Q.rows s * ∫⁻ η, martinKernelAt s η ∂ν := by
  have := G.countable_of_forall_treeLawVisitation_ne_zero Q.rows hs
  have hpos : ∀ R, G.expectedCharge γ Q.rows R ≠ 0 := fun R =>
    (expectedCharge_pos hγ Q R).ne'
  have hr := fun R => (NonnegKernel.green_apply_ne_zero_iff _ s R).1 (hs R)
  have hπ := NonnegKernel.isMartinReference_single hr (treeLawVisitation_ne_top hγ hQ s)
  obtain ⟨hrow, -, hgreen, -⟩ := harmonicCone_doobTransform_expectedCharge hγ hQ
  refine ⟨fun R => (hrow R).symm ▸ le_self_add, hgreen,
    ⟨NonnegKernel.MartinCompactification.doobTransformHomeomorph hpos hQ,
      NonnegKernel.MartinCompactification.doobTransformHomeomorph_ofIndex hpos hQ,
      NonnegKernel.MartinCompactification.image_doobTransformHomeomorph_martinBoundary hpos hQ,
      NonnegKernel.MartinCompactification.image_doobTransformHomeomorph_minimalMartinBoundary
        hpos hQ,
      NonnegKernel.MartinCompactification.martinKernelAt_doobTransformHomeomorph hpos hQ⟩,
    ?_, fun ν hν => ?_⟩
  · have e : {𝔥 : V → ℝ≥0∞ | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} =
        {𝔥 | (G.meanMatrix Q.rows).IsHarmonic 𝔥 ∧
          ∑' o, (Pi.single s 1 : V → ℝ≥0∞) o * 𝔥 o ≠ ⊤} := by
      ext 𝔥
      refine and_congr_right fun h𝔥 => ?_
      rw [NonnegKernel.tsum_single_mul, h𝔥.isExcessive.forall_ne_top_iff hr]
    rw [e]
    exact NonnegKernel.martinRepresentation_bijOn_doobTransform hpos hQ hπ
  · rw [← NonnegKernel.tsum_mul_eq_of_eq_lintegral hν fun _ => rfl]
    simp only [mul_assoc]
    exact NonnegKernel.tsum_single_mul s _

/-- **The cone through the transform at an irreducible mean matrix**: the conclusion of
`CountableSkeleton.harmonicCone_martinRepresentation_doobTransform` at every rule `s`. Here `γ` is a
positive charge and the expected charge of `Q` is finite. -/
theorem harmonicCone_martinRepresentation_doobTransform_of_isIrreducible [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (s : V) :
    NonnegKernel.IsSubstochastic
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
      ν Set.univ = G.expectedCharge γ Q.rows s * ∫⁻ η, martinKernelAt s η ∂ν :=
  harmonicCone_martinRepresentation_doobTransform hγ hQ fun R =>
    (NonnegKernel.green_apply_ne_zero_iff _ s R).2 (hK s R).to_reflTransGen

/-! ### The escape measure -/

variable (G) in
open Classical in
/-- The **escape measure** of `𝔥` seen from the rule `s`: the representing measure of `𝔥` at the
point reference `Pi.single s 1` of the mean matrix of `Q`, a measure on the Martin compactification
of that kernel (`NonnegKernel.martinRepresentingMeasure`), where `𝔥` is excessive and finite at
every rule; the zero measure where it is not. -/
def escapeMeasure [DecidableEq V] (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) (𝔥 : V → ℝ≥0∞) :
    Measure (MartinCompactification (G.meanMatrix Q) (Pi.single s 1)) :=
  if h : (G.meanMatrix Q).IsExcessive 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤ then
    NonnegKernel.martinRepresentingMeasure (G.meanMatrix Q) (Pi.single s 1) h.1 h.2
  else 0

theorem escapeMeasure_eq_martinRepresentingMeasure [DecidableEq V]
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V} {𝔥 : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q).IsExcessive 𝔥) (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    G.escapeMeasure Q s 𝔥 =
      NonnegKernel.martinRepresentingMeasure (G.meanMatrix Q) (Pi.single s 1) hh hfin :=
  dif_pos ⟨hh, hfin⟩

/-- **The escape measure represents its function**: from a rule `s` whose tree-law visitation is
nonzero and finite at every rule, for `𝔥` harmonic and finite, the escape measure of `𝔥` is finite,
carried by the minimal Martin boundary at `Pi.single s 1`, of mass `𝔥 s`, and
`𝔥 R = ∫⁻ ξ, Mk(R, ξ) ∂ν` at every rule. -/
theorem escapeMeasure_represents [DecidableEq V] {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V}
    (hs : ∀ R, (G.meanMatrix Q).green s R ≠ 0) (ht : ∀ R, (G.meanMatrix Q).green s R ≠ ⊤)
    {𝔥 : V → ℝ≥0∞} (hh : (G.meanMatrix Q).IsHarmonic 𝔥) (hfin : ∀ R, 𝔥 R ≠ ⊤) :
    IsFiniteMeasure (G.escapeMeasure Q s 𝔥) ∧
      G.escapeMeasure Q s 𝔥 (minimalMartinBoundary (G.meanMatrix Q) (Pi.single s 1))ᶜ = 0 ∧
      G.escapeMeasure Q s 𝔥 Set.univ = 𝔥 s ∧
      ∀ R, 𝔥 R = ∫⁻ ξ, martinKernelAt R ξ ∂(G.escapeMeasure Q s 𝔥) := by
  have := G.countable_of_forall_treeLawVisitation_ne_zero Q hs
  have hπ := NonnegKernel.isMartinReference_single
    (fun R => (NonnegKernel.green_apply_ne_zero_iff _ s R).1 (hs R)) ht
  have hm : ∑' o, (Pi.single s 1 : V → ℝ≥0∞) o * 𝔥 o ≠ ⊤ := by
    rw [NonnegKernel.tsum_single_mul]; exact hfin s
  rw [escapeMeasure_eq_martinRepresentingMeasure hh.isExcessive hfin]
  refine ⟨NonnegKernel.isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm,
    hh.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfin hm, ?_,
    NonnegKernel.lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm⟩
  rw [NonnegKernel.martinRepresentingMeasure_univ, NonnegKernel.tsum_single_mul]

/-- **The escape measure is the only representing measure on the minimal boundary**: from a rule
`s` whose tree-law visitation is nonzero and finite at every rule, a finite measure carried by the
minimal Martin boundary at `Pi.single s 1` that represents `𝔥` is the escape measure of `𝔥`. -/
theorem escapeMeasure_eq_of_eq_lintegral [DecidableEq V] {Q : ∀ R, G.Production R → ℝ≥0∞}
    {s : V} (hs : ∀ R, (G.meanMatrix Q).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix Q).green s R ≠ ⊤) {𝔥 : V → ℝ≥0∞}
    {ν : Measure (MartinCompactification (G.meanMatrix Q) (Pi.single s 1))} [IsFiniteMeasure ν]
    (hν : ν (minimalMartinBoundary (G.meanMatrix Q) (Pi.single s 1))ᶜ = 0)
    (hrep : ∀ R, 𝔥 R = ∫⁻ ξ, martinKernelAt R ξ ∂ν) :
    G.escapeMeasure Q s 𝔥 = ν := by
  have := G.countable_of_forall_treeLawVisitation_ne_zero Q hs
  have hπ := NonnegKernel.isMartinReference_single
    (fun R => (NonnegKernel.green_apply_ne_zero_iff _ s R).1 (hs R)) ht
  obtain rfl : 𝔥 = fun R => ∫⁻ ξ, martinKernelAt R ξ ∂ν := funext hrep
  have hh := NonnegKernel.isHarmonic_lintegral_martinKernelAt
    (NonnegKernel.ae_isHarmonic_martinKernelAt_of_compl hν)
  have hfin := NonnegKernel.lintegral_martinKernelAt_ne_top hπ ν
  rw [escapeMeasure_eq_martinRepresentingMeasure hh.isExcessive hfin]
  exact NonnegKernel.martinRepresentingMeasure_eq_of_eq_lintegral hπ hν hh.isExcessive hfin
    fun _ => rfl

/-- **The escape measure of the harmonic part**: at a charge positive on every production and a
solved charge `x` of a closed share profile, when the mean matrix of the pricing output reaches
every rule from `s`, the escape measure of the harmonic part `𝔥 = x − y` is finite, carried by the
minimal Martin boundary at `Pi.single s 1`, of mass `𝔥 s`, and represents `𝔥`. -/
theorem IsSolvedCharge.escapeMeasure_harmonicPart_represents [DecidableEq V]
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    IsFiniteMeasure (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)) ∧
      G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)
        (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 ∧
      G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) Set.univ =
        G.harmonicPart γ sp x s ∧
      ∀ R, G.harmonicPart γ sp x R = ∫⁻ ξ, martinKernelAt R ξ
        ∂(G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)) :=
  escapeMeasure_represents hs (hx.treeLawVisitation_ne_top hγ hm s) (hx.isHarmonic_harmonicPart hm)
    hx.harmonicPart_ne_top

end CountableSkeleton

end PricedGrammars
